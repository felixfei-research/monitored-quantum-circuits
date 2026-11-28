import Research.BrickworkCylinders
import Research.QuantumErasureResummation
import Research.Constants
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The concrete temporal wall budget and raw-mask exponential bound

The wall family, its minimum physical capacity, its count and the number
of marked negative gates all come from the actual brickwork geometry.
This file sums that proved count and inserts the manuscript constants.
-/

namespace Research.QuantumTemporalBudget

open scoped BigOperators
open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkPaths Research.BrickworkCylinders
open Research.BrickworkGraphMask Research.TemporalCore
open Research.Constants

noncomputable def markedCount (n T : ℕ) (W : Finset (Edge (2 * n) T)) : ℕ :=
  (minusGateVertices (gateExtension (canonicalSpin n T W)) W).card

noncomputable def wallBudget (n T : ℕ) (γ τ : ℝ) : ℝ :=
  ∑ W ∈ positiveWalls n T, γ ^ markedCount n T W * τ ^ (physicalCrossings W).card

/-- The actual positive-wall catalogue has a convergent geometric budget.
Neither its count nor its minimum cut size is an input hypothesis. -/
theorem wallBudget_le_geometric {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {γ τ : ℝ} (hγ : 1 ≤ γ) (hτ : 0 ≤ τ) (hθ : 8 * γ ^ 3 * τ < 1) :
    wallBudget n T γ τ ≤ (T + 1 : ℝ) * (8 * γ ^ 3 * τ) ^ (2 * n) /
      (1 - 8 * γ ^ 3 * τ) := by
  classical
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ
  let R := Fintype.card (RealEdge (2 * n) T) + 1
  let I := Finset.Ico (2 * n) R
  have hmem (W : Finset (Edge (2 * n) T)) (hW : W ∈ positiveWalls n T) :
      (physicalCrossings W).card ∈ I := by
    apply Finset.mem_Ico.mpr
    exact ⟨positiveWalls_capacity hn hT hW,
      lt_of_le_of_lt (Finset.card_le_univ _) (Nat.lt_succ_self _)⟩
  have hgroup :
      (∑ W ∈ positiveWalls n T, γ ^ (3 * (physicalCrossings W).card) *
        τ ^ (physicalCrossings W).card) =
      ∑ r ∈ I, (((positiveWalls n T).filter
        (fun W => (physicalCrossings W).card = r)).card : ℝ) * γ ^ (3 * r) * τ ^ r := by
    calc
      _ = ∑ W ∈ positiveWalls n T, ∑ r ∈ I,
          if (physicalCrossings W).card = r then γ ^ (3 * r) * τ ^ r else 0 := by
        apply Finset.sum_congr rfl
        intro W hW
        simp [hmem W hW]
      _ = ∑ r ∈ I, ∑ W ∈ positiveWalls n T,
          if (physicalCrossings W).card = r then γ ^ (3 * r) * τ ^ r else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_filter]
        simp [mul_assoc]
  calc
    wallBudget n T γ τ ≤ ∑ W ∈ positiveWalls n T,
        γ ^ (3 * (physicalCrossings W).card) * τ ^ (physicalCrossings W).card := by
      apply Finset.sum_le_sum
      intro W hW
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hτ _)
      exact pow_le_pow_right₀ hγ (positiveWalls_minusGateVertices_le_three_real hW)
    _ = ∑ r ∈ I, (((positiveWalls n T).filter
        (fun W => (physicalCrossings W).card = r)).card : ℝ) * γ ^ (3 * r) * τ ^ r := hgroup
    _ ≤ ∑ r ∈ I, (T + 1 : ℝ) * (8 * γ ^ 3 * τ) ^ r := by
      apply Finset.sum_le_sum
      intro r _
      have hc : ((positiveWalls n T).filter
          (fun W => (physicalCrossings W).card = r)).card ≤ (T + 1) * 8 ^ r := by
        exact (positiveWalls_count r).trans
          ((Nat.mul_le_mul_right _ (leftAnchors_card_le (2 * n) T)).trans
            (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      have hcR : (((positiveWalls n T).filter
          (fun W => (physicalCrossings W).card = r)).card : ℝ) ≤ (T + 1 : ℝ) * 8 ^ r := by
        exact_mod_cast hc
      calc
        _ ≤ ((T + 1 : ℝ) * 8 ^ r) * γ ^ (3 * r) * τ ^ r := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcR (pow_nonneg hγ0 _)) (pow_nonneg hτ _)
        _ = (T + 1 : ℝ) * (8 * γ ^ 3 * τ) ^ r := by simp [mul_pow, pow_mul, mul_assoc]
    _ = (T + 1 : ℝ) * ∑ r ∈ I, (8 * γ ^ 3 * τ) ^ r := by rw [Finset.mul_sum]
    _ ≤ (T + 1 : ℝ) * ((8 * γ ^ 3 * τ) ^ (2 * n) / (1 - 8 * γ ^ 3 * τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact geom_sum_Ico_le_of_lt_one (by positivity) hθ
    _ = _ := by ring

theorem gamma_ge_one {q : ℝ} (hq : 256 ≤ q) : 1 ≤ gamma q := by
  have hpos := (gamma_pos_and_le hq).1
  have hs : 0 < Real.sqrt (1 - 1 / q ^ 4) := by
    simpa only [gamma, one_div_pos] using hpos
  have hsle : Real.sqrt (1 - 1 / q ^ 4) ≤ 1 := by
    have h := Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (show 0 ≤ 1 / q ^ 4 by positivity))
    simpa using h
  simpa only [one_div_one, gamma] using one_div_le_one_div_of_le hs hsle

/-- The paper's exact K, theta and horizon bound, now applied to the actual
canonical wall catalogue, follow from the proved geometric enumeration. -/
theorem manuscript_wallBudget {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {q p : ℝ} (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    wallBudget n T (gamma q) (tau q p) ≤ K q p * (T + 1) * theta q p ^ (2 * n) := by
  have hγ := gamma_ge_one hq
  have hθ := theta_nonneg_and_lt hq hp0 hp1
  have hθ1 : theta q p < 1 := by linarith
  have hden : 0 < 1 - theta q p := sub_pos.mpr hθ1
  have hbase := wallBudget_le_geometric hn hT hγ (tau_nonneg hp0 hp1)
    (show 8 * gamma q ^ 3 * tau q p < 1 from hθ1)
  change wallBudget n T (gamma q) (tau q p) ≤
    (T + 1 : ℝ) * theta q p ^ (2 * n) / (1 - theta q p) at hbase
  have hK : 1 / (1 - theta q p) ≤ K q p := by
    unfold K
    apply div_le_div_of_nonneg_right _ hden.le
    have hg4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hγ 4
    norm_num at hg4
    nlinarith
  calc
    _ ≤ (T + 1 : ℝ) * theta q p ^ (2 * n) / (1 - theta q p) := hbase
    _ = (1 / (1 - theta q p)) * ((T + 1 : ℝ) * theta q p ^ (2 * n)) := by ring
    _ ≤ K q p * ((T + 1 : ℝ) * theta q p ^ (2 * n)) :=
      mul_le_mul_of_nonneg_right hK (mul_nonneg (by positivity) (pow_nonneg hθ.1 _))
    _ = _ := by ring

/-- The local fourth-moment coefficient is exactly the square of the
manuscript's gamma, rather than an independently chosen upper bound. -/
theorem gamma_squared_ratio {q : ℝ} (hq : 256 ≤ q) :
    gamma q ^ 2 = q ^ 4 / (q ^ 4 - 1) := by
  have hq0 : 0 < q := by linarith
  have hq4 : 1 < q ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 256) hq 4
    norm_num at hh
    linarith
  have hdiv : 1 / q ^ 4 < 1 := (div_lt_one (pow_pos hq0 4)).mpr hq4
  rw [gamma, div_pow, one_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - 1 / q ^ 4)]
  field_simp

/-- Exact conversion of the proved product-Haar HS coefficient to the
gamma-per-marked-gate and q^(-1/2)-per-surviving-edge factors. -/
theorem cut_norm_coefficient {q : ℝ} (hq : 256 ≤ q) (b u : ℕ) :
    Real.sqrt ((q ^ 4 / (q ^ 4 - 1)) ^ b * q⁻¹ ^ u) =
      gamma q ^ b * (1 / Real.sqrt q) ^ u := by
  have hγ0 : 0 ≤ gamma q := (gamma_pos_and_le hq).1.le
  have hq0 : 0 ≤ q := by linarith
  have hratio : 0 ≤ q ^ 4 / (q ^ 4 - 1) := by rw [← gamma_squared_ratio hq]; positivity
  apply (Real.sqrt_eq_iff_eq_sq (by positivity)
    (mul_nonneg (pow_nonneg hγ0 _) (pow_nonneg (by positivity) _))).mpr
  have hgb : (gamma q ^ b) ^ 2 = (q ^ 4 / (q ^ 4 - 1)) ^ b := by
    rw [← pow_mul, Nat.mul_comm b 2, pow_mul, gamma_squared_ratio hq]
  have ht : (1 / Real.sqrt q) ^ 2 = q⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hq0, one_div]
  have htu : ((1 / Real.sqrt q) ^ u) ^ 2 = q⁻¹ ^ u := by
    rw [← pow_mul, Nat.mul_comm u 2, pow_mul, ht]
  rw [mul_pow, hgb, htu]

/-- The actual original-mask compatible-wall sum satisfies the explicit
temporal exponential budget used by the quantum-memory proof. -/
theorem raw_positive_wall_resummation {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {q p : ℝ} (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    (∑ σ : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) σ *
      ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
        ∏ W ∈ J, (gamma q ^ markedCount n T W *
          survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) σ)
            (physicalCrossings W))) ≤
      Real.exp (K q p * (T + 1) * theta q p ^ (2 * n)) - 1 := by
  have hγ0 := (gamma_pos_and_le hq).1.le
  have ht1 : 1 / Real.sqrt q ≤ 1 := (inv_sqrt_le hq).trans (by norm_num)
  have hraw := Research.QuantumErasureResummation.raw_compatible_sum_le_uniform_exp
    (by omega : 0 < T) (positiveWalls n T) p (1 / Real.sqrt q)
    (fun W => gamma q ^ markedCount n T W) hp0 (by linarith) (by positivity) ht1
    (fun _ _ => pow_nonneg hγ0 _)
  change _ ≤ Real.exp (wallBudget n T (gamma q) (tau q p)) - 1 at hraw
  exact hraw.trans (sub_le_sub_right
    (Real.exp_le_exp.mpr (manuscript_wallBudget hn hT hq hp0 hp1)) 1)

end Research.QuantumTemporalBudget
