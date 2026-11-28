import Research.QuantumMinEntropy

/-!
# Measurable actual ordered physical eigenvalues

The sorted Hermitian eigenvalues are identified with successive actual
Ky Fan sums. This derives their measurability without assuming a measurable
eigenbasis or a spectral regularity theorem.
-/

namespace Research.QuantumOrderedSpectrum

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Research.QuantumCutCore Research.SpectralKyFan
open Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn

private theorem cutoff_subset_sum {A : Type*} [Fintype A] [DecidableEq A]
    (x : A → ℝ) (P W : Finset A) (hcard : W.card = P.card) (t : ℝ)
    (hin : ∀ i ∈ P, t ≤ x i) (hout : ∀ i, i ∉ P → x i ≤ t) :
    (∑ i ∈ W, x i) ≤ ∑ i ∈ P, x i := by
  have hp (i : A) : (if i ∈ W then x i else 0) ≤
      (if i ∈ W then t else 0) + (if i ∈ P then x i - t else 0) := by
    by_cases hW : i ∈ W <;> by_cases hP : i ∈ P <;> simp only [hW, hP, if_true, if_false, add_zero, zero_add]
    · linarith
    · exact hout i hP
    · exact sub_nonneg.mpr (hin i hP)
    · exact le_rfl
  calc
    _ = ∑ i : A, if i ∈ W then x i else 0 := by simp
    _ ≤ ∑ i : A, ((if i ∈ W then t else 0) + (if i ∈ P then x i - t else 0)) :=
      Finset.sum_le_sum (fun i _ => hp i)
    _ = (W.card : ℝ) * t + ∑ i ∈ P, (x i - t) := by simp [Finset.sum_add_distrib]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [hcard]

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def initialSegment (e : Fin (Fintype.card A) ≃ A) (r : ℕ) (hr : r ≤ Fintype.card A) : Finset A :=
  Finset.univ.image (fun i : Fin r => e ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)

omit [DecidableEq A] in
theorem prefix_injective (e : Fin (Fintype.card A) ≃ A) (r : ℕ) (hr : r ≤ Fintype.card A) :
    Function.Injective (fun i : Fin r => e ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun j : Fin (Fintype.card A) => j.val) (e.injective h)

theorem prefix_card (e : Fin (Fintype.card A) ≃ A) (r : ℕ) (hr : r ≤ Fintype.card A) :
    (initialSegment e r hr).card = r := by
  rw [initialSegment, Finset.card_image_of_injective _ (prefix_injective e r hr)]
  simp

theorem mem_prefix (e : Fin (Fintype.card A) ≃ A) (r : ℕ) (hr : r ≤ Fintype.card A) (a : A) :
    a ∈ initialSegment e r hr ↔ (e.symm a).val < r := by
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    simpa only [Equiv.symm_apply_apply] using i.isLt
  · intro ha
    refine Finset.mem_image.mpr ⟨⟨(e.symm a).val, ha⟩, Finset.mem_univ _, ?_⟩
    exact e.apply_symm_apply a

theorem prefix_sum (e : Fin (Fintype.card A) ≃ A) (r : ℕ) (hr : r ≤ Fintype.card A)
    (x : A → ℝ) :
    (∑ i ∈ initialSegment e r hr, x i) = ∑ i : Fin r, x (e ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) := by
  rw [initialSegment, Finset.sum_image]
  exact fun i _ j _ h => prefix_injective e r hr h

/-- The actual sorted initialSegment attains the finite Ky Fan maximum. -/
theorem topSum_eq_sorted_prefix (e : Fin (Fintype.card A) ≃ A) (x : A → ℝ)
    (hx : Antitone (fun i => x (e i))) (r : ℕ) (hr : r ≤ Fintype.card A) :
    topSum x r hr = ∑ i : Fin r, x (e ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) := by
  rw [← prefix_sum e r hr x]
  apply le_antisymm
  · obtain ⟨W, hW, he⟩ := topSum_attained x r hr
    rw [← he]
    by_cases hz : r = 0
    · have hWe : W = ∅ := Finset.card_eq_zero.mp (hW.trans hz)
      have hPe : initialSegment e r hr = ∅ := Finset.card_eq_zero.mp ((prefix_card e r hr).trans hz)
      simp [hWe, hPe]
    · let k : Fin (Fintype.card A) := ⟨r - 1, by omega⟩
      apply cutoff_subset_sum x (initialSegment e r hr) W (hW.trans (prefix_card e r hr).symm) (x (e k))
      · intro a ha
        have hi := (mem_prefix e r hr a).mp ha
        have hh := hx (show e.symm a ≤ k by change (e.symm a).val ≤ r - 1; omega)
        simpa only [Equiv.apply_symm_apply] using hh
      · intro a ha
        have hi : r ≤ (e.symm a).val := Nat.le_of_not_gt (fun h => ha ((mem_prefix e r hr a).mpr h))
        have hh := hx (show k ≤ e.symm a by change r - 1 ≤ (e.symm a).val; omega)
        simpa only [Equiv.apply_symm_apply] using hh
  · exact subset_sum_le_topSum x r hr (initialSegment e r hr) (prefix_card e r hr)

variable {R : Type*} [Fintype R]

noncomputable def orderedEigenvalues (C : Matrix R A ℂ) : Fin (Fintype.card A) → ℝ :=
  (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues₀

/-- Ky Fan's top-r value is the sum of the first r actual sorted physical
eigenvalues, with no eigenvalue permutation supplied by the caller. -/
theorem conditionalSchmidtMass_eq_ordered_sum (C : Matrix R A ℂ) (r : ℕ) (hr : r ≤ Fintype.card A) :
    conditionalSchmidtMass C r =
      ∑ i : Fin r, orderedEigenvalues C ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ := by
  let e : Fin (Fintype.card A) ≃ A := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Fin (Fintype.card A)) :
      (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues (e i) = orderedEigenvalues C i := by
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, orderedEigenvalues]
  unfold conditionalSchmidtMass kyFan
  simp only [min_eq_left hr]
  rw [topSum_eq_sorted_prefix e _ (by
    simpa only [he, orderedEigenvalues] using
      (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues₀_antitone)]
  exact Finset.sum_congr rfl (fun i _ => he _)

/-- Each actual sorted eigenvalue is the difference of two proved
measurable top-mass observables. -/
theorem orderedEigenvalue_eq_difference (C : Matrix R A ℂ) (i : Fin (Fintype.card A)) :
    orderedEigenvalues C i = conditionalSchmidtMass C (i.val + 1) - conditionalSchmidtMass C i.val := by
  rw [conditionalSchmidtMass_eq_ordered_sum C (i.val + 1) i.isLt,
    conditionalSchmidtMass_eq_ordered_sum C i.val (Nat.le_of_lt i.isLt), Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last]
  ring

theorem orderedEigenvalues_measurable : Measurable (orderedEigenvalues (R := R) (A := A)) := by
  apply measurable_pi_lambda
  intro i
  have he : (fun C : Matrix R A ℂ => orderedEigenvalues C i) =
      fun C => conditionalSchmidtMass C (i.val + 1) - conditionalSchmidtMass C i.val := by
    funext C
    exact orderedEigenvalue_eq_difference C i
  rw [he]
  exact (measurable_conditionalSchmidtMass (i.val + 1)).sub (measurable_conditionalSchmidtMass i.val)

theorem orderedEigenvalues_nonneg (C : Matrix R A ℂ) (i : Fin (Fintype.card A)) :
    0 ≤ orderedEigenvalues C i := by
  let e : Fin (Fintype.card A) ≃ A := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h := (normalizedPhysicalMarginal_posSemidef C).eigenvalues_nonneg (e i)
  simpa only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, orderedEigenvalues] using h

theorem orderedEigenvalues_sum (C : Matrix R A ℂ) (hC : hsSq C ≠ 0) :
    (∑ i, orderedEigenvalues C i) = 1 := by
  let e : Fin (Fintype.card A) ≃ A := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Fin (Fintype.card A)) :
      (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues (e i) = orderedEigenvalues C i := by
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply, orderedEigenvalues]
  rw [← show (∑ i, (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues (e i)) =
      ∑ i, orderedEigenvalues C i from Finset.sum_congr rfl (fun i _ => he i), e.sum_comp]
  have ht : (∑ i, (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues i) =
      realTrace (normalizedPhysicalMarginal C) := by
    simp [realTrace, (normalizedPhysicalMarginal_posSemidef C).isHermitian.trace_eq_sum_eigenvalues]
  rw [ht, normalizedPhysicalMarginal, Research.QuantumCutCore.realTrace_real_smul,
    physicalMarginal_realTrace, inv_mul_cancel₀ hC]

theorem orderedEigenvalue_le_top_one (C : Matrix R A ℂ) (i : Fin (Fintype.card A)) :
    orderedEigenvalues C i ≤ conditionalSchmidtMass C 1 := by
  have hA : 1 ≤ Fintype.card A := by have := i.isLt; omega
  rw [conditionalSchmidtMass_eq_ordered_sum C 1 hA]
  simpa using (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues₀_antitone
    (show (⟨0, hA⟩ : Fin (Fintype.card A)) ≤ i from Nat.zero_le i.val)

theorem orderedEigenvalues_zero (C : Matrix R A ℂ) (hC : hsSq C = 0) :
    orderedEigenvalues C = 0 := by
  funext i
  rw [orderedEigenvalue_eq_difference]
  simp [conditionalSchmidtMass_eq, hC]

end Research.QuantumOrderedSpectrum
