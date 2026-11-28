import Research.BrickworkSpatialCylinders
import Research.QuantumTemporalBudget

/-!
# The actual spatial wall budget under the original measurement mask

All geometric inputs come from the canonical finite physical gate-spin
cylinders: one fixed top anchor, nonreference cut capacity, exact length
exponent and a height-independent binary count. This module averages those
actual cuts over the original site-time masks before summing their weights.
The quantum identification with a spatial product-input resource is a
separate boundary-map statement, not an assumption of these estimates.
-/

namespace Research.QuantumSpatialBudget

open scoped BigOperators
open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkPaths Research.BrickworkCochain
open Research.BrickworkSpatial Research.BrickworkSpatialCylinders
open Research.BrickworkGraphMask Research.TemporalCore Research.Constants

noncomputable def markedCount (n T : ℕ) (W : Finset (Edge (2 * n) T)) : ℕ :=
  (spatialMinusGates (canonicalSpatialSpin n T W) W).card

noncomputable def wallBudget (n T : ℕ) (γ τ : ℝ) : ℝ :=
  ∑ W ∈ anchoredWalls n T, γ ^ markedCount n T W * τ ^ (spatialCrossings W).card

/-- The actual single-anchor catalogue has exactly the manuscript's
height-independent geometric budget. -/
theorem wallBudget_le_geometric {n T : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    {γ τ : ℝ} (hγ : 1 ≤ γ) (hτ : 0 ≤ τ) (hθ : 8 * γ ^ 3 * τ < 1) :
    wallBudget n T γ τ ≤ 16 * γ ^ 4 * (8 * γ ^ 3 * τ) ^ n /
      (1 - 8 * γ ^ 3 * τ) := by
  classical
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ
  let R := Fintype.card (RealEdge (2 * n) T) + 1
  let I := Finset.Ico n R
  have hmem (W : Finset (Edge (2 * n) T)) (hW : W ∈ anchoredWalls n T) :
      (spatialCrossings W).card ∈ I := by
    apply Finset.mem_Ico.mpr
    exact ⟨anchoredWalls_capacity hn hT hW,
      lt_of_le_of_lt (Finset.card_le_univ _) (Nat.lt_succ_self _)⟩
  have hgroup :
      (∑ W ∈ anchoredWalls n T, γ ^ (3 * (spatialCrossings W).card + 4) *
        τ ^ (spatialCrossings W).card) =
      ∑ r ∈ I, (((anchoredWalls n T).filter
        (fun W => (spatialCrossings W).card = r)).card : ℝ) * γ ^ (3 * r + 4) * τ ^ r := by
    calc
      _ = ∑ W ∈ anchoredWalls n T, ∑ r ∈ I,
          if (spatialCrossings W).card = r then γ ^ (3 * r + 4) * τ ^ r else 0 := by
        apply Finset.sum_congr rfl
        intro W hW
        simp [hmem W hW]
      _ = ∑ r ∈ I, ∑ W ∈ anchoredWalls n T,
          if (spatialCrossings W).card = r then γ ^ (3 * r + 4) * τ ^ r else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [← Finset.sum_filter]
        simp [mul_assoc]
  calc
    wallBudget n T γ τ ≤ ∑ W ∈ anchoredWalls n T,
        γ ^ (3 * (spatialCrossings W).card + 4) * τ ^ (spatialCrossings W).card := by
      apply Finset.sum_le_sum
      intro W hW
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hτ _)
      exact pow_le_pow_right₀ hγ (anchoredWalls_spatialMinusGates_le hW)
    _ = ∑ r ∈ I, (((anchoredWalls n T).filter
        (fun W => (spatialCrossings W).card = r)).card : ℝ) * γ ^ (3 * r + 4) * τ ^ r := hgroup
    _ ≤ ∑ r ∈ I, (16 * γ ^ 4) * (8 * γ ^ 3 * τ) ^ r := by
      apply Finset.sum_le_sum
      intro r _
      have hc : ((anchoredWalls n T).filter
          (fun W => (spatialCrossings W).card = r)).card ≤ 16 * 8 ^ r :=
        (anchoredWalls_count r).le
      have hcR : (((anchoredWalls n T).filter
          (fun W => (spatialCrossings W).card = r)).card : ℝ) ≤ 16 * 8 ^ r := by
        exact_mod_cast hc
      calc
        _ ≤ (16 * 8 ^ r) * γ ^ (3 * r + 4) * τ ^ r := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcR (pow_nonneg hγ0 _)) (pow_nonneg hτ _)
        _ = _ := by simp only [pow_add, pow_mul, mul_pow]; ring
    _ = (16 * γ ^ 4) * ∑ r ∈ I, (8 * γ ^ 3 * τ) ^ r := by rw [Finset.mul_sum]
    _ ≤ (16 * γ ^ 4) * ((8 * γ ^ 3 * τ) ^ n / (1 - 8 * γ ^ 3 * τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact geom_sum_Ico_le_of_lt_one (by positivity) hθ
    _ = _ := by ring

/-- The exact source constants K and theta, with no height factor. -/
theorem manuscript_wallBudget {n T : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    {q p : ℝ} (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    wallBudget n T (gamma q) (tau q p) ≤ K q p * theta q p ^ n := by
  have hθ := theta_nonneg_and_lt hq hp0 hp1
  have hθ1 : 8 * gamma q ^ 3 * tau q p < 1 := by change theta q p < 1; linarith
  have hb := wallBudget_le_geometric hn hT (Research.QuantumTemporalBudget.gamma_ge_one hq)
    (tau_nonneg hp0 hp1) hθ1
  change _ ≤ 16 * gamma q ^ 4 * theta q p ^ n / (1 - theta q p) at hb
  calc
    _ ≤ _ := hb
    _ = _ := by unfold K; ring

/-- Exact original-mask averaging of the canonical single-wall sum. The
reference bonds are absent from each spatial crossing set by construction. -/
theorem raw_anchored_wall_exact {n T : ℕ} (hT : 0 < T) (p t : ℝ)
    (a : Finset (Edge (2 * n) T) → ℝ) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      ∑ W ∈ anchoredWalls n T, a W *
        survivalFactor t (graphMask hT η) (spatialCrossings W)) =
      ∑ W ∈ anchoredWalls n T, a W * ∏ e ∈ spatialCrossings W,
        (graphProbability hT p e + (1 - graphProbability hT p e) * t) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W _
  calc
    _ = a W * ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        survivalFactor t (graphMask hT η) (spatialCrossings W) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro η _
      ring
    _ = _ := by rw [raw_cut_erasure_exact]

theorem raw_anchored_wall_le_uniform {n T : ℕ} (hT : 0 < T)
    {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a : Finset (Edge (2 * n) T) → ℝ) (ha : ∀ W ∈ anchoredWalls n T, 0 ≤ a W) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      ∑ W ∈ anchoredWalls n T, a W *
        survivalFactor t (graphMask hT η) (spatialCrossings W)) ≤
      ∑ W ∈ anchoredWalls n T, a W *
        (2 * p + (1 - 2 * p) * t) ^ (spatialCrossings W).card := by
  rw [raw_anchored_wall_exact]
  apply Finset.sum_le_sum
  intro W hW
  apply mul_le_mul_of_nonneg_left _ (ha W hW)
  have h := raw_cut_erasure_le hT hp0 hp1 ht0 ht1 (spatialCrossings W)
  rw [raw_cut_erasure_exact] at h
  exact h

/-- Original elementary measurements satisfy the spatial K theta^n wall
budget with the actual physical prescribed-minus-gate exponent. -/
theorem raw_spatial_wall_sum_le {n T : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    {q p : ℝ} (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      ∑ W ∈ anchoredWalls n T, gamma q ^ markedCount n T W *
        survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) η)
          (spatialCrossings W)) ≤ K q p * theta q p ^ n := by
  have hγ0 := (gamma_pos_and_le hq).1.le
  have ht1 : 1 / Real.sqrt q ≤ 1 := (inv_sqrt_le hq).trans (by norm_num)
  have hb := raw_anchored_wall_le_uniform (by omega : 0 < T) hp0 (by linarith)
    (by positivity : 0 ≤ 1 / Real.sqrt q) ht1
    (fun W => gamma q ^ markedCount n T W) (fun _ _ => pow_nonneg hγ0 _)
  change _ ≤ wallBudget n T (gamma q) (tau q p) at hb
  exact hb.trans (manuscript_wallBudget hn hT hq hp0 hp1)

end Research.QuantumSpatialBudget
