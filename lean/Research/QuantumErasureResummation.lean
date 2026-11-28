import Research.BrickworkPaths
import Research.BrickworkGraphMask

/-!
# Erasure-first compatible-wall resummation for the original brickwork mask

The contour edge universe includes auxiliary fan diagonals and need not be
finite. Random variables live only on the actual finite site-time mask.
Disjoint physical cuts follow from simultaneous component occurrence, and
the raw mask is averaged before the compatibility constraint is discarded.
-/

namespace Research.QuantumErasureResummation

open scoped BigOperators
open Research.TemporalCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkFaces Research.BrickworkFaceRealization
open Research.BrickworkGraphMask

variable {L T : ℕ}

theorem compatible_physical_cuts_disjoint {J : Finset (Finset (Edge L T))}
    (hJ : compatible actualEnds (triangles L T) J) :
    Set.PairwiseDisjoint (↑J : Set (Finset (Edge L T))) (@physicalCrossings L T) := by
  classical
  rcases hJ with ⟨σ, hσ⟩
  intro W hW Z hZ hne
  apply Finset.disjoint_left.mpr
  intro e heW heZ
  have hd := occurring_components_disjoint actualEnds (triangles L T) σ
    (hσ W hW) (hσ Z hZ) hne
  exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp heW).2 (Finset.mem_filter.mp heZ).2

/-- Exact averaging of an entire compatible family, under the original
measurement opportunities. No independent-effective-edge premise occurs. -/
theorem raw_compatible_family_exact (hT : 0 < T) (p t : ℝ)
    (a : Finset (Edge L T) → ℝ) {J : Finset (Finset (Edge L T))}
    (hJ : compatible actualEnds (triangles L T) J) :
    (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
      ∏ W ∈ J, (a W * survivalFactor t (graphMask hT σ) (physicalCrossings W))) =
      ∏ W ∈ J, (a W * ∏ e ∈ physicalCrossings W,
        (graphProbability hT p e + (1 - graphProbability hT p e) * t)) := by
  classical
  have hdis := compatible_physical_cuts_disjoint hJ
  have hfactor (σ : Opportunity L T → Bool) :
      (∏ W ∈ J, survivalFactor t (graphMask hT σ) (physicalCrossings W)) =
        survivalFactor t (graphMask hT σ) (J.biUnion physicalCrossings) := by
    exact (Finset.prod_biUnion hdis).symm
  simp_rw [Finset.prod_mul_distrib, hfactor]
  calc
    _ = (∏ W ∈ J, a W) * (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
        survivalFactor t (graphMask hT σ) (J.biUnion physicalCrossings)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      exact mul_left_comm _ _ _
    _ = (∏ W ∈ J, a W) * ∏ e ∈ J.biUnion physicalCrossings,
        (graphProbability hT p e + (1 - graphProbability hT p e) * t) := by
      rw [raw_cut_erasure_exact]
    _ = _ := by rw [Finset.prod_biUnion hdis]

theorem raw_compatible_sum_le_exp (hT : 0 < T)
    (Γ : Finset (Finset (Edge L T))) (p t : ℝ) (a : Finset (Edge L T) → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t)
    (ha : ∀ W ∈ Γ, 0 ≤ a W) :
    (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
      ∑ J ∈ compatibleFamilies actualEnds (triangles L T) Γ,
        ∏ W ∈ J, (a W * survivalFactor t (graphMask hT σ) (physicalCrossings W))) ≤
      Real.exp (∑ W ∈ Γ, a W * ∏ e ∈ physicalCrossings W,
        (graphProbability hT p e + (1 - graphProbability hT p e) * t)) - 1 := by
  classical
  let c : Finset (Edge L T) → ℝ := fun W => a W * ∏ e ∈ physicalCrossings W,
    (graphProbability hT p e + (1 - graphProbability hT p e) * t)
  have hc : ∀ W ∈ Γ, 0 ≤ c W := by
    intro W hW
    apply mul_nonneg (ha W hW)
    apply Finset.prod_nonneg
    intro e _
    have he := graphProbability_bounds hT hp0 hp1 e
    exact add_nonneg he.1 (mul_nonneg (sub_nonneg.mpr he.2.1) ht)
  have hF : compatibleFamilies actualEnds (triangles L T) Γ ⊆ Γ.powerset.erase ∅ := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hsub, hne, _⟩
    exact Finset.mem_erase.mpr ⟨hne.ne_empty, hsub⟩
  have havg :
      (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
        ∑ J ∈ compatibleFamilies actualEnds (triangles L T) Γ,
          ∏ W ∈ J, (a W * survivalFactor t (graphMask hT σ) (physicalCrossings W))) =
      ∑ J ∈ compatibleFamilies actualEnds (triangles L T) Γ, ∏ W ∈ J, c W := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J hJ
    exact raw_compatible_family_exact hT p t a (Finset.mem_filter.mp hJ).2.2
  rw [havg]
  exact nonempty_family_sum_le_exp Γ _ c hF hc

/-- The manuscript's exponential compatible-wall budget, now on the actual
site-time masks and physical cuts, including never-erased reference bonds. -/
theorem raw_compatible_sum_le_uniform_exp (hT : 0 < T)
    (Γ : Finset (Finset (Edge L T))) (p t : ℝ) (a : Finset (Edge L T) → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : ∀ W ∈ Γ, 0 ≤ a W) :
    (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
      ∑ J ∈ compatibleFamilies actualEnds (triangles L T) Γ,
        ∏ W ∈ J, (a W * survivalFactor t (graphMask hT σ) (physicalCrossings W))) ≤
      Real.exp (∑ W ∈ Γ, a W *
        (2 * p + (1 - 2 * p) * t) ^ (physicalCrossings W).card) - 1 := by
  apply (raw_compatible_sum_le_exp hT Γ p t a hp0 hp1 ht0 ha).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro W hW
  apply mul_le_mul_of_nonneg_left _ (ha W hW)
  have h := raw_cut_erasure_le hT hp0 hp1 ht0 ht1 (physicalCrossings W)
  rw [raw_cut_erasure_exact] at h
  exact h

end Research.QuantumErasureResummation
