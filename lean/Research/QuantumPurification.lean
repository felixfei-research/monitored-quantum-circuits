import Research.InstrumentTree
import Research.QuantumChannel
import Mathlib.Analysis.Matrix.Order

/-!
# Finite-horizon maximal inequality for the actual reference spectrum

The spectral quantity is the finite maximum of the actual Hermitian
eigenvalues. Its convexity follows from positive-matrix order bounds.
A finite stopping argument on the physical Born record tree gives a maximal
probability bound with no factor proportional to the number of times.
-/

namespace Research.QuantumPurification

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Research.BornConservation Research.InstrumentTree

variable {A : ℕ → Type*} [∀ n, Fintype (A n)]

def hasHit (x : (n : ℕ) → History A n → ℝ) (a : ℝ) :
    (n : ℕ) → History A n → Prop
  | 0, h => a ≤ x 0 h
  | n + 1, (h, b) => hasHit x a n h ∨ a ≤ x (n + 1) (h, b)

noncomputable def hitMass (w x : (n : ℕ) → History A n → ℝ) (a : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ h : History A N, if hasHit x a N h then w N h else 0

private noncomputable def hitSurplus
    (w x : (n : ℕ) → History A n → ℝ) (a : ℝ) (n : ℕ) (h : History A n) : ℝ := by
  classical
  exact if hasHit x a n h then w n h * (x n h - a) else 0

private theorem hitSurplus_step
    (w x : (n : ℕ) → History A n → ℝ) (a : ℝ) (n : ℕ) (h : History A n)
    (hw : ∀ b : A n, 0 ≤ w (n + 1) (h, b))
    (hmass : (∑ b : A n, w (n + 1) (h, b)) = w n h)
    (hsub : w n h * x n h ≤ ∑ b : A n, w (n + 1) (h, b) * x (n + 1) (h, b)) :
    hitSurplus w x a n h ≤ ∑ b : A n, hitSurplus w x a (n + 1) (h, b) := by
  classical
  by_cases hh : hasHit x a n h
  · have hchild (b : A n) : hasHit x a (n + 1) (h, b) := Or.inl hh
    simp only [hitSurplus, if_pos hh, if_pos (hchild _)]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]
    linarith
  · rw [hitSurplus, if_neg hh]
    apply Finset.sum_nonneg
    intro b _
    by_cases hb : hasHit x a (n + 1) (h, b)
    · rw [hitSurplus, if_pos hb]
      exact mul_nonneg (hw b) (sub_nonneg.mpr (hb.resolve_left hh))
    · rw [hitSurplus, if_neg hb]

/-- Finite Doob inequality on the nested history space, proved by the
nonnegative surplus after the first threshold crossing. -/
theorem finite_history_maximal_bound
    (w x : (n : ℕ) → History A n → ℝ) (a : ℝ) (N : ℕ)
    (hw : ∀ n, n ≤ N → ∀ h, 0 ≤ w n h)
    (hx : ∀ h, 0 ≤ x N h)
    (hmass : ∀ n, n < N → ∀ h,
      (∑ b : A n, w (n + 1) (h, b)) = w n h)
    (hsub : ∀ n, n < N → ∀ h,
      w n h * x n h ≤ ∑ b : A n, w (n + 1) (h, b) * x (n + 1) (h, b)) :
    a * hitMass w x a N ≤ ∑ h : History A N, w N h * x N h := by
  classical
  have hzero : 0 ≤ ∑ h : History A 0, hitSurplus w x a 0 h := by
    apply Finset.sum_nonneg
    intro h _
    by_cases hh : hasHit x a 0 h
    · rw [hitSurplus, if_pos hh]
      exact mul_nonneg (hw 0 (Nat.zero_le N) h) (sub_nonneg.mpr hh)
    · rw [hitSurplus, if_neg hh]
  have hstep (n : ℕ) (hn : n < N) :
      (∑ h : History A n, hitSurplus w x a n h) ≤
        ∑ h : History A (n + 1), hitSurplus w x a (n + 1) h := by
    calc
      _ ≤ ∑ h : History A n, ∑ b : A n, hitSurplus w x a (n + 1) (h, b) :=
        Finset.sum_le_sum (fun h _ => hitSurplus_step w x a n h
          (fun b => hw (n + 1) (Nat.succ_le_of_lt hn) (h, b))
          (hmass n hn h) (hsub n hn h))
      _ = _ := (Fintype.sum_prod_type
        (fun h : History A n × A n => hitSurplus w x a (n + 1) h)).symm
  have hnonneg : 0 ≤ ∑ h : History A N, hitSurplus w x a N h :=
    hzero.trans (Research.PrefixControl.prefix_le_terminal hstep (Nat.zero_le N))
  have hupper : (∑ h : History A N, hitSurplus w x a N h) ≤
      (∑ h : History A N, w N h * x N h) - a * hitMass w x a N := by
    unfold hitMass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro h _
    by_cases hh : hasHit x a N h
    · simp only [hitSurplus, if_pos hh]
      ring_nf
      rfl
    · simp only [hitSurplus, if_neg hh, mul_zero, sub_zero]
      exact mul_nonneg (hw N le_rfl h) (hx h)
  linarith

noncomputable def largestEigenvalue {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hρ.isHermitian.eigenvalues

/-- The chosen quantity is exactly the largest eigenvalue of a positive
matrix, not the entrywise matrix norm. -/
theorem largestEigenvalue_isGreatest {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    IsGreatest (Set.range hρ.isHermitian.eigenvalues) (largestEigenvalue hd ρ hρ) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hρ.isHermitian.eigenvalues
  refine ⟨⟨i, hi.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact Finset.le_sup' _ (Finset.mem_univ j)

theorem largestEigenvalue_nonneg {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    0 ≤ largestEigenvalue hd ρ hρ :=
  (hρ.eigenvalues_nonneg ⟨0, hd⟩).trans (Finset.le_sup' _ (Finset.mem_univ _))

/-- A scalar positive-matrix upper bound is equivalent to bounding the
largest actual eigenvalue. No norm or variational formula is presumed. -/
theorem largestEigenvalue_le_iff {d : ℕ} (hd : 0 < d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (c : ℝ) :
    largestEigenvalue hd ρ hρ ≤ c ↔
      (c • (1 : Matrix (Fin d) (Fin d) ℂ) - ρ).PosSemidef := by
  rw [largestEigenvalue, Finset.sup'_le_iff]
  constructor
  · intro h
    have hh : ρ ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c := by
      apply le_algebraMap_of_spectrum_le (ha := hρ.isHermitian)
      intro x hx
      rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact h i (Finset.mem_univ i)
    simpa only [Algebra.algebraMap_eq_smul_one] using hh
  · intro h i _
    have hh : ρ ≤ algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) c := by
      simpa only [Algebra.algebraMap_eq_smul_one] using h
    apply (le_algebraMap_iff_spectrum_le hρ.isHermitian).mp hh
    rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩

theorem normalizedReference_posSemidef {R Q : Type*} [Fintype R] [Fintype Q]
    (C : Matrix R Q ℂ) : (normalizedReference C).PosSemidef := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose C).smul
    (inv_nonneg.mpr (bornWeight_nonneg C))
  convert h using 1
  ext i j
  simp [normalizedReference, reference, Complex.real_smul]

variable {Q : ℕ → Type*} [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)]

noncomputable def trajectoryLargest {d : ℕ} (hd : 0 < d)
    (C : Matrix (Fin d) (Q 0) ℂ) (K : Instrument A Q)
    (n : ℕ) (h : History A n) : ℝ :=
  largestEigenvalue hd (normalizedReference (amplitude C K n h))
    (normalizedReference_posSemidef _)

noncomputable def purificationHitProbability {d : ℕ} (hd : 0 < d)
    (C : Matrix (Fin d) (Q 0) ℂ) (K : Instrument A Q) (a : ℝ) (N : ℕ) : ℝ :=
  hitMass (fun n h => bornWeight (amplitude C K n h)) (trajectoryLargest hd C K) a N

private theorem instrument_largest_mean {d : ℕ} (hd : 0 < d)
    {Q₀ Q₁ H : Type*} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [Fintype H]
    (C : Matrix (Fin d) Q₀ ℂ) (K : H → Matrix Q₁ Q₀ ℂ)
    (hcomplete : ∑ h, (K h).conjTranspose * K h = 1) :
    bornWeight C * largestEigenvalue hd (normalizedReference C) (normalizedReference_posSemidef C) ≤
      ∑ h, bornWeight (branch C (K h)) * largestEigenvalue hd
        (normalizedReference (branch C (K h))) (normalizedReference_posSemidef _) := by
  by_cases hC : bornWeight C = 0
  · rw [hC, zero_mul]
    exact Finset.sum_nonneg fun h _ => mul_nonneg (bornWeight_nonneg _)
      (largestEigenvalue_nonneg hd _ _)
  · let p : H → ℝ := fun h => bornWeight (branch C (K h)) / bornWeight C
    let ρ : H → Matrix (Fin d) (Fin d) ℂ := fun h => normalizedReference (branch C (K h))
    let ell : H → ℝ := fun h => largestEigenvalue hd (ρ h) (normalizedReference_posSemidef _)
    have hp : ∀ h, 0 ≤ p h := fun h => conditionalBornWeight_nonneg C (K h)
    have hbary : (∑ h, p h • ρ h) = normalizedReference C :=
      conditional_reference_barycenter C K hcomplete
    have hpos : ((∑ h, p h * ell h) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        normalizedReference C).PosSemidef := by
      have hs := Research.QuantumChannel.posSemidef_sum Finset.univ
        (fun h => p h • (ell h • (1 : Matrix (Fin d) (Fin d) ℂ) - ρ h))
        (fun h _ => ((largestEigenvalue_le_iff hd (ρ h)
          (normalizedReference_posSemidef _) (ell h)).mp le_rfl).smul (hp h))
      simpa only [smul_sub, smul_smul, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hbary] using hs
    have hm := (largestEigenvalue_le_iff hd (normalizedReference C)
      (normalizedReference_posSemidef C) _).mpr hpos
    calc
      _ ≤ bornWeight C * ∑ h, p h * ell h :=
        mul_le_mul_of_nonneg_left hm (bornWeight_nonneg C)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        dsimp only [p, ell, ρ]
        rw [← mul_assoc, mul_comm (bornWeight C), div_mul_cancel₀ _ hC]

/-- The true Born probability of crossing a reference-eigenvalue threshold
at any prefix is controlled by the terminal first moment. The process law
and the submartingale inequality are both derived from the actual Kraus
instrument, with all zero-weight records retained. -/
theorem physical_reference_maximal_bound {d : ℕ} (hd : 0 < d)
    (C : Matrix (Fin d) (Q 0) ℂ) (K : Instrument A Q) (a : ℝ) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    a * purificationHitProbability hd C K a N ≤
      ∑ h : History A N, bornWeight (amplitude C K N h) * trajectoryLargest hd C K N h := by
  apply finite_history_maximal_bound
  · exact fun _ _ _ => bornWeight_nonneg _
  · exact fun _ => largestEigenvalue_nonneg hd _ _
  · intro n hn h
    exact sum_bornWeight_branch (amplitude C K n h) (K n h) (hcomplete n hn h)
  · intro n hn h
    exact instrument_largest_mean hd (amplitude C K n h) (K n h) (hcomplete n hn h)

theorem physical_reference_hit_probability_le {d : ℕ} (hd : 0 < d)
    (C : Matrix (Fin d) (Q 0) ℂ) (K : Instrument A Q) {a : ℝ} (ha : 0 < a) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    purificationHitProbability hd C K a N ≤
      (∑ h : History A N, bornWeight (amplitude C K N h) * trajectoryLargest hd C K N h) / a := by
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm a] using physical_reference_maximal_bound hd C K a N hcomplete

end Research.QuantumPurification
