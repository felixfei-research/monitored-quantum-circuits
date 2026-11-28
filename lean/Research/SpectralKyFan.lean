import Research.QuantumRecoveryMatrix
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# Actual top-eigenvalue masses and their effect variational formula

The top-R sum is defined as the maximum over R-element subsets of the
actual Hermitian eigenvalue list. The finite optimization and matrix
variational representation are proved from that definition.
-/

namespace Research.SpectralKyFan

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Research.QuantumCutCore Research.QuantumRecoveryMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def topSum (x : n → ℝ) (r : ℕ) (hr : r ≤ Fintype.card n) : ℝ :=
  (Finset.univ.powersetCard r).sup'
    (Finset.powersetCard_nonempty.mpr (by simpa using hr)) (fun W => ∑ i ∈ W, x i)

omit [DecidableEq n] in
theorem topSum_zero (x : n → ℝ) : topSum x 0 (Nat.zero_le _) = 0 := by
  simp [topSum]

omit [DecidableEq n] in
theorem topSum_attained (x : n → ℝ) (r : ℕ) (hr : r ≤ Fintype.card n) :
    ∃ W : Finset n, W.card = r ∧ (∑ i ∈ W, x i) = topSum x r hr := by
  obtain ⟨W, hW, heq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.powersetCard r)
    (Finset.powersetCard_nonempty.mpr (by simpa using hr)) (fun W => ∑ i ∈ W, x i)
  exact ⟨W, (Finset.mem_powersetCard.mp hW).2, heq.symm⟩

omit [DecidableEq n] in
theorem subset_sum_le_topSum (x : n → ℝ) (r : ℕ) (hr : r ≤ Fintype.card n)
    (W : Finset n) (hW : W.card = r) : (∑ i ∈ W, x i) ≤ topSum x r hr := by
  unfold topSum
  exact Finset.le_sup' (fun Z : Finset n => ∑ i ∈ Z, x i)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW⟩)

/-- An optimal R-subset has an actual nonnegative cutoff separating its
selected and unselected eigenvalues. The exchange argument is finite. -/
theorem topSum_cutoff (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) (r : ℕ)
    (hr0 : 0 < r) (hr : r ≤ Fintype.card n) :
    ∃ W : Finset n, ∃ t : ℝ, W.card = r ∧ 0 ≤ t ∧
      (∀ i ∈ W, t ≤ x i) ∧ (∀ i, i ∉ W → x i ≤ t) ∧
      (∑ i ∈ W, x i) = topSum x r hr := by
  obtain ⟨W, hcard, hmax⟩ := topSum_attained x r hr
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image W x hne
  refine ⟨W, x j, hcard, hx j, hjmin, ?_, hmax⟩
  intro i hi
  have hi' : i ∉ W.erase j := fun h => hi (Finset.mem_of_mem_erase h)
  have hzcard : (insert i (W.erase j)).card = r := by
    rw [Finset.card_insert_of_notMem hi', Finset.card_erase_of_mem hj]
    omega
  have hh := subset_sum_le_topSum x r hr (insert i (W.erase j)) hzcard
  rw [← hmax, Finset.sum_insert hi'] at hh
  have he := Finset.sum_erase_add W x hj
  linarith

/-- The finite linear-program inequality for fractional occupation weights.
It derives the top-R spectral bound for an arbitrary quantum effect. -/
theorem fractional_sum_le_topSum (x p : n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (r : ℕ) (hr : r ≤ Fintype.card n) (hpsum : (∑ i, p i) ≤ r) :
    (∑ i, p i * x i) ≤ topSum x r hr := by
  by_cases hr0 : r = 0
  · subst r
    have hpz : ∀ i, p i = 0 := by
      have hzero : (∑ i, p i) = 0 := le_antisymm (by simpa using hpsum)
        (Finset.sum_nonneg (fun i _ => hp0 i))
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp0 i)).mp
        hzero i (Finset.mem_univ i)
    simp [hpz, topSum]
  · obtain ⟨W, t, hcard, ht, hsel, hother, hmass⟩ :=
      topSum_cutoff x hx r (Nat.pos_of_ne_zero hr0) hr
    have hpoint (i : n) : p i * x i ≤ p i * t + if i ∈ W then x i - t else 0 := by
      by_cases hi : i ∈ W
      · rw [if_pos hi]
        have h := mul_nonneg (sub_nonneg.mpr (hp1 i)) (sub_nonneg.mpr (hsel i hi))
        nlinarith
      · rw [if_neg hi, add_zero]
        exact mul_le_mul_of_nonneg_left (hother i hi) (hp0 i)
    calc
      _ ≤ ∑ i, (p i * t + if i ∈ W then x i - t else 0) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = (∑ i, p i) * t + ∑ i ∈ W, (x i - t) := by
        simp [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (r : ℝ) * t + ∑ i ∈ W, (x i - t) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hpsum ht) _
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hmass]
        ring

noncomputable def kyFan (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) : ℝ := topSum hρ.isHermitian.eigenvalues r hr

private theorem psd_diagonal_re_nonneg {B : Mat n} (hB : B.PosSemidef) (i : n) :
    0 ≤ (B i i).re := by
  simpa [← Pi.single_star] using hB.re_dotProduct_nonneg (Pi.single i (1 : ℂ))

private theorem realTrace_mul_diagonal (B : Mat n) (x : n → ℝ) :
    realTrace (B * Matrix.diagonal (fun i => (x i : ℂ))) = ∑ i, (B i i).re * x i := by
  simp [realTrace, Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

/-- Every actual positive effect below identity with trace at most R is
bounded by the top-R sum of the actual density-matrix eigenvalues. -/
theorem effect_le_kyFan (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) (P : Mat n)
    (hP : P.PosSemidef) (hP1 : ((1 : Mat n) - P).PosSemidef)
    (htr : realTrace P ≤ r) : realTrace (P * ρ) ≤ kyFan ρ hρ r hr := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let B : Mat n := U.val.conjTranspose * P * U.val
  let p : n → ℝ := fun i => (B i i).re
  have hB : B.PosSemidef := hP.conjTranspose_mul_mul_same U.val
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  have hU' : U.val * U.val.conjTranspose = 1 := U.prop.2
  have hB1 : ((1 : Mat n) - B).PosSemidef := by
    convert hP1.conjTranspose_mul_mul_same U.val using 1
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
  have hp0 : ∀ i, 0 ≤ p i := fun i => psd_diagonal_re_nonneg hB i
  have hp1 : ∀ i, p i ≤ 1 := by
    intro i
    have hi := psd_diagonal_re_nonneg hB1 i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hi
    exact sub_nonneg.mp hi
  have hpSum : (∑ i, p i) ≤ r := by
    have ht : (∑ i, p i) = realTrace P := by
      calc
        _ = realTrace B := by simp [realTrace, Matrix.trace, p]
        _ = realTrace P := by
          unfold B realTrace
          rw [Matrix.trace_mul_cycle, hU', one_mul]
    rw [ht]
    exact htr
  have hval : realTrace (P * ρ) = ∑ i, p i * hρ.isHermitian.eigenvalues i := by
    have hrep : ρ = U.val * Matrix.diagonal
        (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * U.val.conjTranspose :=
      hρ.isHermitian.spectral_theorem
    calc
      _ = realTrace (P * (U.val * Matrix.diagonal
          (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * U.val.conjTranspose)) :=
        congrArg (fun X : Mat n => realTrace (P * X)) hrep
      _ = realTrace (B * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ))) := by
        unfold B realTrace
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      _ = _ := realTrace_mul_diagonal _ _
  rw [hval]
  exact fractional_sum_le_topSum _ p hρ.eigenvalues_nonneg hp0 hp1 r hr hpSum

private theorem conjugate_mul (U : Matrix.unitaryGroup n ℂ) (X Y : Mat n) :
    (U.val * X * U.val.conjTranspose) * (U.val * Y * U.val.conjTranspose) =
      U.val * (X * Y) * U.val.conjTranspose := by
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  calc
    _ = U.val * (X * (U.val.conjTranspose * U.val) * Y) * U.val.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one]

/-- A concrete spectral projector attains the variational bound and has
exactly the required trace budget. The maximum is not an extra premise. -/
theorem kyFan_attained_effect (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    ∃ P : Mat n, P.PosSemidef ∧ ((1 : Mat n) - P).PosSemidef ∧
      realTrace P = r ∧ realTrace (P * ρ) = kyFan ρ hρ r hr := by
  classical
  obtain ⟨W, hcard, hmass⟩ := topSum_attained hρ.isHermitian.eigenvalues r hr
  let U := hρ.isHermitian.eigenvectorUnitary
  let D : Mat n := Matrix.diagonal (fun i => if i ∈ W then (1 : ℂ) else 0)
  let P : Mat n := U.val * D * U.val.conjTranspose
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i ∈ W then 1 else 0
    split_ifs <;> norm_num
  have hD1 : ((1 : Mat n) - D).PosSemidef := by
    have heq : (1 : Mat n) - D =
        Matrix.diagonal (fun i => if i ∈ W then (0 : ℂ) else 1) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i ∈ W <;> simp [D, hi]
      · simp [D, hij]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i ∈ W then 0 else 1
    split_ifs <;> norm_num
  have hP : P.PosSemidef := hD.mul_mul_conjTranspose_same U.val
  have hU : U.val * U.val.conjTranspose = 1 := U.prop.2
  have hP1 : ((1 : Mat n) - P).PosSemidef := by
    convert hD1.mul_mul_conjTranspose_same U.val using 1
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
  have htrace : realTrace P = r := by
    dsimp only [P]
    rw [realTrace_unitary_conjugate]
    simp [D, realTrace, Matrix.trace_diagonal, hcard]
  have hvalue : realTrace (P * ρ) = ∑ i ∈ W, hρ.isHermitian.eigenvalues i := by
    have hrep : ρ = U.val * Matrix.diagonal
        (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) * U.val.conjTranspose :=
      hρ.isHermitian.spectral_theorem
    calc
      _ = realTrace ((U.val * D * U.val.conjTranspose) *
          (U.val * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ)) *
            U.val.conjTranspose)) := congrArg (fun X : Mat n => realTrace (P * X)) hrep
      _ = realTrace (D * Matrix.diagonal (fun i => (hρ.isHermitian.eigenvalues i : ℂ))) := by
        rw [conjugate_mul, realTrace_unitary_conjugate]
      _ = _ := by
        simp [D, realTrace, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact ⟨P, hP, hP1, htrace, hvalue.trans hmass⟩

theorem kyFan_nonneg (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) : 0 ≤ kyFan ρ hρ r hr := by
  obtain ⟨W, _, heq⟩ := topSum_attained hρ.isHermitian.eigenvalues r hr
  rw [kyFan, ← heq]
  exact Finset.sum_nonneg fun i _ => hρ.eigenvalues_nonneg i

theorem kyFan_le_trace (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) : kyFan ρ hρ r hr ≤ realTrace ρ := by
  obtain ⟨W, _, heq⟩ := topSum_attained hρ.isHermitian.eigenvalues r hr
  rw [kyFan, ← heq]
  calc
    _ ≤ ∑ i, hρ.isHermitian.eigenvalues i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W)
        (fun i _ _ => hρ.eigenvalues_nonneg i)
    _ = realTrace ρ := by
      simp [realTrace, hρ.isHermitian.trace_eq_sum_eigenvalues]

end Research.SpectralKyFan
