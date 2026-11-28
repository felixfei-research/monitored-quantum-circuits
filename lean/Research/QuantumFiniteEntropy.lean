import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# Finite spectral entropies, including zero eigenvalues

For every finite probability spectrum the positive-index Renyi entropy,
with the Shannon value at index one, lies between its min-entropy and the
logarithm of the register dimension. No entropy comparison is an input.
-/

namespace Research.QuantumFiniteEntropy

open scoped BigOperators

variable {I : Type*} [Fintype I]

noncomputable def shannon (v : I → ℝ) : ℝ := -∑ i, v i * Real.log (v i)

noncomputable def renyi (v : I → ℝ) (α : ℝ) : ℝ :=
  if α = 1 then shannon v else Real.log (∑ i, (v i) ^ α) / (1 - α)

theorem probability_entry_le_one (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) (i : I) : v i ≤ 1 := by
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)

theorem probability_card_pos (v : I → ℝ) (hsum : ∑ i, v i = 1) :
    0 < Fintype.card I := by
  by_contra h
  letI : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
  simp at hsum

theorem power_sum_pos (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) (α : ℝ) : 0 < ∑ i, (v i) ^ α := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hv i)).mp
    (show 0 < ∑ i, v i by rw [hsum]; norm_num)
  exact (Real.rpow_pos_of_pos hi α).trans_le
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hv j) α) (Finset.mem_univ i))

private theorem power_split {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) :
    x ^ α = x * x ^ (α - 1) := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx]
    simp only [Real.zero_rpow hα.ne', zero_mul]
  · calc
      x ^ α = x ^ (1 + (α - 1)) := by congr 1; ring
      _ = x ^ (1 : ℝ) * x ^ (α - 1) := Real.rpow_add hx _ _
      _ = x * x ^ (α - 1) := by rw [Real.rpow_one]

theorem shannon_ge_min (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) {m : ℝ} (hmax : ∀ i, v i ≤ m) :
    -Real.log m ≤ shannon v := by
  have h : (∑ i, v i * Real.log (v i)) ≤ Real.log m := by
    calc
      _ ≤ ∑ i, v i * Real.log m := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hv i).eq_or_lt with hi | hi
        · simp only [← hi, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log hi (hmax i)) hi.le
      _ = Real.log m := by rw [← Finset.sum_mul, hsum, one_mul]
  exact neg_le_neg h

theorem renyi_ge_min (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) {m α : ℝ} (hm : 0 < m) (hmax : ∀ i, v i ≤ m)
    (hα : 0 < α) : -Real.log m ≤ renyi v α := by
  by_cases he : α = 1
  · rw [renyi, if_pos he]
    exact shannon_ge_min v hv hsum hmax
  rw [renyi, if_neg he]
  rcases lt_or_gt_of_ne he with hlt | hgt
  · have hp : m ^ (α - 1) ≤ ∑ i, (v i) ^ α := by
      calc
        m ^ (α - 1) = ∑ i, v i * m ^ (α - 1) := by rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ ∑ i, (v i) ^ α := by
          apply Finset.sum_le_sum
          intro i _
          rcases (hv i).eq_or_lt with hi | hi
          · simp only [← hi, zero_mul, Real.zero_rpow hα.ne', le_refl]
          · rw [power_split hi.le hα]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hi (hmax i) (by linarith)) hi.le
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hm (α - 1)) hp
    rw [Real.log_rpow hm] at hh
    apply (le_div_iff₀ (by linarith : 0 < 1 - α)).mpr
    nlinarith
  · have hp : (∑ i, (v i) ^ α) ≤ m ^ (α - 1) := by
      calc
        _ ≤ ∑ i, v i * m ^ (α - 1) := by
          apply Finset.sum_le_sum
          intro i _
          rw [power_split (hv i) hα]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hv i) (hmax i) (by linarith)) (hv i)
        _ = m ^ (α - 1) := by rw [← Finset.sum_mul, hsum, one_mul]
    have hh := Real.log_le_log (power_sum_pos v hv hsum α) hp
    rw [Real.log_rpow hm] at hh
    apply (le_div_iff_of_neg (by linarith : 1 - α < 0)).mpr
    nlinarith

private theorem uniform_weights (v : I → ℝ) (hsum : ∑ i, v i = 1) :
    (∑ _i : I, (Fintype.card I : ℝ)⁻¹) = 1 ∧
      (∑ i, (Fintype.card I : ℝ)⁻¹ * v i) = (Fintype.card I : ℝ)⁻¹ := by
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (probability_card_pos v hsum).ne'
  constructor
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN]
  · rw [← Finset.mul_sum, hsum, mul_one]

private theorem card_mul_inv_rpow {N α : ℝ} (hN : 0 < N) :
    N * (N⁻¹) ^ α = N ^ (1 - α) := by
  rw [← Real.rpow_neg_eq_inv_rpow, sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]

theorem shannon_le_log_card (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) : shannon v ≤ Real.log (Fintype.card I) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast probability_card_pos v hsum
  have hw := uniform_weights v hsum
  have hpoint (i : I) : -(v i * Real.log (v i)) ≤
      v i * Real.log (Fintype.card I) + (Fintype.card I : ℝ)⁻¹ - v i := by
    rcases (hv i).eq_or_lt with hi | hi
    · simp only [← hi, zero_mul, neg_zero, zero_add, sub_zero]
      exact inv_nonneg.mpr hN.le
    · have h := Real.one_sub_inv_le_log_of_pos (mul_pos hN hi)
      have hh := mul_le_mul_of_nonneg_left h hi.le
      have hcancel : v i * ((Fintype.card I : ℝ) * v i)⁻¹ = (Fintype.card I : ℝ)⁻¹ := by
        field_simp
      rw [Real.log_mul hN.ne' hi.ne', mul_sub, mul_one, hcancel, mul_add] at hh
      linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, one_mul, hw.1, add_sub_cancel_right] at h
  exact h

theorem renyi_le_log_card (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) {α : ℝ} (hα : 0 < α) :
    renyi v α ≤ Real.log (Fintype.card I) := by
  by_cases he : α = 1
  · rw [renyi, if_pos he]
    exact shannon_le_log_card v hv hsum
  rw [renyi, if_neg he]
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast probability_card_pos v hsum
  have hw := uniform_weights v hsum
  rcases lt_or_gt_of_ne he with hlt | hgt
  · have h := (Real.concaveOn_rpow hα.le hlt.le).le_map_sum
      (t := Finset.univ) (w := fun _ : I => (Fintype.card I : ℝ)⁻¹)
      (p := v) (fun _ _ => inv_nonneg.mpr hN.le) hw.1 (fun i _ => hv i)
    simp only [smul_eq_mul] at h
    rw [hw.2, ← Finset.mul_sum] at h
    have hh := mul_le_mul_of_nonneg_left h hN.le
    rw [card_mul_inv_rpow hN] at hh
    simp only [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at hh
    have hl := Real.log_le_log (power_sum_pos v hv hsum α) hh
    rw [Real.log_rpow hN] at hl
    apply (div_le_iff₀ (by linarith : 0 < 1 - α)).mpr
    nlinarith
  · have h := (convexOn_rpow hgt.le).map_sum_le
      (t := Finset.univ) (w := fun _ : I => (Fintype.card I : ℝ)⁻¹)
      (p := v) (fun _ _ => inv_nonneg.mpr hN.le) hw.1 (fun i _ => hv i)
    simp only [smul_eq_mul] at h
    rw [hw.2, ← Finset.mul_sum] at h
    have hh := mul_le_mul_of_nonneg_left h hN.le
    rw [card_mul_inv_rpow hN] at hh
    simp only [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at hh
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hN (1 - α)) hh
    rw [Real.log_rpow hN] at hl
    apply (div_le_iff_of_neg (by linarith : 1 - α < 0)).mpr
    nlinarith

theorem renyi_nonneg (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, v i = 1) {α : ℝ} (hα : 0 < α) : 0 ≤ renyi v α := by
  simpa only [Real.log_one, neg_zero] using
    renyi_ge_min v hv hsum (by norm_num : (0 : ℝ) < 1)
      (probability_entry_le_one v hv hsum) hα

/-- The proved spectral entropy rate already implies the manuscript's
explicit von Neumann coefficient at every allowed chain length. -/
theorem explicit_entropy_coefficient {L : ℕ} (hL : 128 ≤ L) :
    (Real.log 2 / 64) * L ≤ (Real.log (4 / 3 : ℝ) / 3) * L - Real.log 66 := by
  have hLR : (128 : ℝ) ≤ L := by exact_mod_cast hL
  have hlower := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  norm_num at hlower
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at htwo
  have hupper : Real.log 66 ≤ 7 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 66)
      (by norm_num : (66 : ℝ) ≤ 2 ^ 7)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hmul₁ := mul_nonneg (sub_nonneg.mpr hlower) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  have hmul₂ := mul_nonneg (sub_nonneg.mpr htwo) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  nlinarith

end Research.QuantumFiniteEntropy
