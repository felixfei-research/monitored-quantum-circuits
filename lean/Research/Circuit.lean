import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A scalar spectral step in record-assisted polar recovery

Sources: monitored-circuit manuscript, scientific_source/modules/
07_spectrum_consequences.tex (the trace-zero spectral-mass estimate) and
09_encoding_recovery.tex, subsection "Recovery keeps every outcome".

This file proves the finite spectral-vector inequalities used AFTER
diagonalizing normalized reference states. It does not formalize the
matrix spectral theorem, the polar decoder, Haar/Born restoration, or the
many-body memory theorem.
-/

namespace Research.Circuit

open scoped BigOperators

/-- A trace-zero diagonal vector has at most half its L1 mass on any subset.
This is the scalar spectral version of the factor `1/2` used in
module 07's deterministic spectral transfer lemma. -/
theorem zero_sum_subset_le_half_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (hz : ∑ i, z i = 0) (s : Finset ι) :
    (∑ i ∈ s, z i) ≤ (∑ i, |z i|) / 2 := by
  have hsplit := Finset.sum_add_sum_compl s z
  rw [hz] at hsplit
  have habssplit := Finset.sum_add_sum_compl s (fun i => |z i|)
  have hs : (∑ i ∈ s, z i) ≤ ∑ i ∈ s, |z i| :=
    Finset.sum_le_sum (fun i _ => le_abs_self (z i))
  have hc : -(∑ i ∈ sᶜ, z i) ≤ ∑ i ∈ sᶜ, |z i| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => neg_le_abs (z i))
  linarith

/-- Any selected spectral mass is bounded by uniform mass plus half the
L1 deviation. Nonnegativity of the entries is unnecessary for this
trace-zero identity, so the theorem states the stronger algebraic fact. -/
theorem uniform_subset_mass_bound (d : ℕ) (hd : 0 < d)
    (p : Fin d → ℝ) (hp_sum : ∑ i, p i = 1) (s : Finset (Fin d)) :
    (∑ i ∈ s, p i) ≤ (s.card : ℝ) / (d : ℝ) +
      (∑ i, |p i - (d : ℝ)⁻¹|) / 2 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hq_sum : (∑ _ : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp [hdR]
  have hz : (∑ i : Fin d, (p i - (d : ℝ)⁻¹)) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum]
    norm_num
  have h := zero_sum_subset_le_half_l1 (fun i => p i - (d : ℝ)⁻¹) hz s
  have heq : (∑ i ∈ s, (p i - (d : ℝ)⁻¹)) =
      (∑ i ∈ s, p i) - (s.card : ℝ) / (d : ℝ) := by
    simp [Finset.sum_sub_distrib, div_eq_mul_inv]
  rw [heq] at h
  linarith

/-- The pointwise overlap bound behind the classical Hellinger/TV estimate. -/
theorem scalar_sqrt_overlap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b - 2 * Real.sqrt a * Real.sqrt b ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · have hprod : a ≤ Real.sqrt a * Real.sqrt b := by
      calc
        a = Real.sqrt a * Real.sqrt a := by
          nlinarith [Real.sq_sqrt ha]
        _ ≤ Real.sqrt a * Real.sqrt b :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a)
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have hprod : b ≤ Real.sqrt a * Real.sqrt b := by
      calc
        b = Real.sqrt b * Real.sqrt b := by
          nlinarith [Real.sq_sqrt hb]
        _ ≤ Real.sqrt a * Real.sqrt b :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

/-- The Bhattacharyya coefficient is at least one minus total variation. -/
theorem affinity_ge_one_sub_half_l1 {ι : Type*} [Fintype ι]
    (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) :
    1 - (∑ i, |p i - q i|) / 2 ≤
      ∑ i, Real.sqrt (p i) * Real.sqrt (q i) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => scalar_sqrt_overlap (p i) (q i) (hp i) (hq i))
  have heq :
      (∑ i, (p i + q i - 2 * Real.sqrt (p i) * Real.sqrt (q i))) =
        2 - 2 * (∑ i, Real.sqrt (p i) * Real.sqrt (q i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hp_sum, hq_sum, mul_assoc, ← Finset.mul_sum]
    norm_num
  rw [heq] at hsum
  linarith

/-- Squaring the affinity loses at most the full L1 distance. -/
theorem affinity_sq_ge_one_sub_l1 {ι : Type*} [Fintype ι]
    (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) :
    1 - (∑ i, |p i - q i|) ≤
      (∑ i, Real.sqrt (p i) * Real.sqrt (q i)) ^ 2 := by
  have h := affinity_ge_one_sub_half_l1 p q hp hq hp_sum hq_sum
  nlinarith [sq_nonneg ((∑ i, Real.sqrt (p i) * Real.sqrt (q i)) - 1)]

/-- The manuscript's uniform-spectrum recovered Bell-overlap bound.

For a density matrix with eigenvalues `p`, the left expression in the
paper is `(Tr sqrt ρ)^2 / d`; the L1 expression is its spectral trace
distance from the maximally mixed state. The identification with matrices
is not part of this scalar theorem.
-/
theorem uniform_recovery_overlap_bound (d : ℕ) (hd : 0 < d)
    (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) :
    1 - (∑ i, |p i - (d : ℝ)⁻¹|) ≤
      (∑ i, Real.sqrt (p i)) ^ 2 / (d : ℝ) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hq : ∀ _ : Fin d, 0 ≤ (d : ℝ)⁻¹ := by
    intro i
    exact inv_nonneg.mpr (Nat.cast_nonneg d)
  have hq_sum : (∑ _ : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp [hdR]
  have h := affinity_sq_ge_one_sub_l1 p (fun _ => (d : ℝ)⁻¹)
    hp hq hp_sum hq_sum
  have heq :
      (∑ i : Fin d, Real.sqrt (p i) * Real.sqrt ((d : ℝ)⁻¹)) ^ 2 =
        (∑ i : Fin d, Real.sqrt (p i)) ^ 2 / (d : ℝ) := by
    simp only [← Finset.sum_mul, mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg d)), div_eq_mul_inv]
  rw [heq] at h
  exact h

/-- Retaining all Born outcomes transfers each branch's error bound to
the entanglement infidelity of the complete corrected channel.

The weights are abstract probabilities here; identifying them with the
physical Born law and identifying the weighted overlap with channel
entanglement fidelity remain outside this theorem.
-/
theorem weighted_infidelity_bound {ι : Type*} [Fintype ι]
    (w overlap error : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hbranch : ∀ i, 1 - error i ≤ overlap i) :
    1 - (∑ i, w i * overlap i) ≤ ∑ i, w i * error i := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hbranch i) (hw i))
  have heq : (∑ i, w i * (1 - error i)) =
      1 - (∑ i, w i * error i) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
  rw [heq] at hsum
  linarith

/-- Complete finite-record scalar specialization of the recovery step.
Each branch has its own normalized nonnegative spectrum, including
branches of zero total probability; every record remains in the sum.
-/
theorem finite_record_recovery_bound {ι : Type*} [Fintype ι]
    (d : ℕ) (hd : 0 < d) (w : ι → ℝ) (p : ι → Fin d → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hw_sum : ∑ h, w h = 1)
    (hp : ∀ h i, 0 ≤ p h i) (hp_sum : ∀ h, ∑ i, p h i = 1) :
    1 - (∑ h, w h * ((∑ i, Real.sqrt (p h i)) ^ 2 / (d : ℝ))) ≤
      ∑ h, w h * (∑ i, |p h i - (d : ℝ)⁻¹|) := by
  apply weighted_infidelity_bound w
    (fun h => (∑ i, Real.sqrt (p h i)) ^ 2 / (d : ℝ))
    (fun h => ∑ i, |p h i - (d : ℝ)⁻¹|) hw hw_sum
  intro h
  exact uniform_recovery_overlap_bound d hd (p h) (hp h) (hp_sum h)

end Research.Circuit
