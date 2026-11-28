import Research.QuantumTemporalDecoupling

/-!
# Temporal quantum error averaged over actual masks and effective labels

The auxiliary label average has exactly q^(-k) weight, with k the actual
number of measured effective wires. Every quantum term is the same original
graph contraction already bounded by the complete compatible-wall expansion.
-/

namespace Research.QuantumTemporalMaskAverage

open scoped BigOperators Matrix
open MeasureTheory Research.HaarChoiCore Research.QuantumVertexRegister
open Research.BrickworkGeometry Research.BrickworkFaces Research.BrickworkFaceRealization
open Research.BrickworkMasks Research.BrickworkGraphMask Research.BrickworkRecords
open Research.TemporalCore Research.BrickworkCylinders Research.Constants
open Research.QuantumTemporalBudget Research.QuantumTemporalDecoupling

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ} {D : Type} [Fintype D] [DecidableEq D]

theorem effectiveRecord_card (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    Fintype.card (EffectiveRecord q hT σ) = q ^ Fintype.card (EffectiveMeasured hT σ) := by
  simp [EffectiveRecord]

theorem physical_register_dimension (hn : 2 ≤ n) (hq : 256 ≤ q) :
    2 ≤ Fintype.card (Fin (2 * n) → Fin q) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact (by omega : 2 ≤ q).trans (Nat.le_self_pow (by omega : 2 * n ≠ 0) q)

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

noncomputable def effectiveLabelMean (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) : ℝ :=
  (∑ r : EffectiveRecord q hT σ,
    ∫ z, temporalError hT (effectiveLabels hT σ r) P z
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) /
      Fintype.card (EffectiveRecord q hT σ)

noncomputable def rawMaskMean (hT : 0 < T) (p : ℝ)
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) : ℝ :=
  ∑ σ : Opportunity (2 * n) T → Bool,
    maskMass (fun _ => p) σ * effectiveLabelMean μ ν hT σ P

omit [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
/-- The label mean uses precisely the auxiliary uniform measure in the
manuscript, with its exponent derived from the actual effective mask. -/
theorem effectiveLabelMean_eq_uniform (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) :
    effectiveLabelMean μ ν hT σ P =
      ((q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ))⁻¹ *
        ∑ r : EffectiveRecord q hT σ,
          ∫ z, temporalError hT (effectiveLabels hT σ r) P z
            ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
  rw [effectiveLabelMean, effectiveRecord_card]
  simp only [Nat.cast_pow, div_eq_mul_inv, mul_comm]

theorem effectiveLabelMean_le (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (σ : Opportunity (2 * n) T → Bool)
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    effectiveLabelMean μ ν (by omega : 0 < T) σ P ≤
      Real.sqrt (Fintype.card D) *
        ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
          ∏ W ∈ J, (gamma q ^ markedCount n T W *
            survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) σ)
              (physicalCrossings W)) := by
  classical
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hc : (0 : ℝ) < Fintype.card (EffectiveRecord q (by omega : 0 < T) σ) := by
    exact_mod_cast (Fintype.card_pos (α := EffectiveRecord q (by omega : 0 < T) σ))
  unfold effectiveLabelMean
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _r : EffectiveRecord q (by omega : 0 < T) σ,
        Real.sqrt (Fintype.card D) *
          ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
            ∏ W ∈ J, (gamma q ^ markedCount n T W *
              survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) σ)
                (physicalCrossings W)) := by
      apply Finset.sum_le_sum
      intro r _
      have hb := global_integral_bound μ ν hn hT hq (physical_register_dimension hn hq) hD hDA
        (effectiveLabels (by omega : 0 < T) σ r) P hP
      simpa only [familyWeight, effectiveLabels_isSome] using hb
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_comm _ _

/-- The complete actual graph-network bound under elementary site-time
Bernoulli masks and the exact auxiliary outcome average. Coverage, multiple
interface norms, erasure independence and the geometric budget are all
proved dependencies rather than hypotheses of this endpoint. -/
theorem rawMaskMean_bound (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    rawMaskMean μ ν (by omega : 0 < T) p P ≤
      Real.sqrt (Fintype.card D) *
        (Real.exp (K q p * (T + 1) * theta q p ^ (2 * n)) - 1) := by
  unfold rawMaskMean
  calc
    _ ≤ ∑ σ : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) σ *
        (Real.sqrt (Fintype.card D) *
          ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
            ∏ W ∈ J, (gamma q ^ markedCount n T W *
              survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) σ)
                (physicalCrossings W))) := by
      apply Finset.sum_le_sum
      intro σ _
      exact mul_le_mul_of_nonneg_left (effectiveLabelMean_le μ ν hn hT hq hD hDA σ P hP)
        (maskMass_nonneg _ (fun _ => hp0) (fun _ => by linarith) σ)
    _ = Real.sqrt (Fintype.card D) *
        (∑ σ : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) σ *
          ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
            ∏ W ∈ J, (gamma q ^ markedCount n T W *
              survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) σ)
                (physicalCrossings W))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (raw_positive_wall_resummation hn hT (by exact_mod_cast hq) hp0 hp1)
      (Real.sqrt_nonneg _)

end Research.QuantumTemporalMaskAverage
