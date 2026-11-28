import Research.QuantumPRLEntropy
import Research.QuantumRenyiEntropy

/-!
# Complete positive-order entropy laws for the original circuit

Every entropy below is the actual spectral entropy of the normalized
literal after-layer trajectory. The original masks, exact raw records,
Born probabilities and canonical Haar measure are retained throughout.
-/

namespace Research.QuantumPRLRenyi

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure
open Research.QuantumCutCore Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn
open Research.QuantumMinEntropy Research.QuantumRenyiEntropy Research.QuantumPRLEntropy
open Research.QuantumVertexRegister (GateIndex)
open Research.BrickworkMasks Research.BrickworkRecords Research.QuantumBrickworkChronology
open Research.QuantumScheduledLaw Research.QuantumRawLayerEvolution Research.QuantumRawObservables
open Research.QuantumSpatialChronology Research.QuantumSpatialBorn Research.QuantumSpatialSpectrum
open Research.QuantumSpatialRawSpectrum Research.QuantumPRLSpectrum
open Research.TemporalCore Research.Constants

variable {n T q : ℕ}

local instance scheduledRecordMeasurable (hT : 0 < T) (η : Opportunity (2 * n) T → Bool) :
    MeasurableSpace (Record q (scheduledMask hT η)) := ⊤
local instance scheduledRecordSingleton (hT : 0 < T) (η : Opportunity (2 * n) T → Bool) :
    MeasurableSingletonClass (Record q (scheduledMask hT η)) := ⟨fun _ => trivial⟩

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

noncomputable def renyiMean (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool) (β : ℝ≥0∞) : ℝ :=
  ∫ ω, entropy β (cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis hn hT)
      (initialAmplitude hq α) outputCut ω)
    ∂bornJoint (scheduledMask hT η) (circuitBasis hn hT) (initialAmplitude hq α)
      (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ))

noncomputable def rawRenyiMean (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool) (β : ℝ≥0∞) : ℝ :=
  ∫ U, ∑ r : RawRecord q η, hsSq (literalCutCoefficient hn hT hq α η r U) *
    entropy β (literalCutCoefficient hn hT hq α η r U)
    ∂Measure.pi (fun _ : GateIndex n T => μ)

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]

/-- The comparison uses the genuine spectral entropy under the actual
Born probability law. Integrability follows from the proved dimension bound. -/
theorem mean_dominates_minEntropy (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) {β : ℝ≥0∞} (hβ : 0 < β) :
    entropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η ≤
      renyiMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η β := by
  let C := cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis (by omega : 0 < n) hT)
    (initialAmplitude (by omega : 0 < q) α) outputCut
  let ρ := bornJoint (scheduledMask hT η) (circuitBasis (by omega : 0 < n) hT)
    (initialAmplitude (by omega : 0 < q) α)
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ))
  letI : IsProbabilityMeasure ρ := bornJoint_isProbability (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) _
    (initialAmplitude_mass (by omega : 0 < q) α hα)
  have hA : 0 < Fintype.card (Fin n → Fin q) := by
    have := half_register_dimension hn hq
    omega
  have hC : Measurable C := measurable_cutTrajectoryCoefficient (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
  exact integral_mono (minEntropy_integrable ρ hA C hC) (entropy_integrable ρ hA hβ C hC)
    (fun ω => minEntropy_le_entropy hA hβ (C ω))

theorem renyiMean_eq_effective_sum (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) {β : ℝ≥0∞} (hβ : 0 < β) :
    renyiMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η β =
      ∫ U, ∑ r : EffectiveRecord q hT η,
        hsSq (physicalCutCoefficient (by omega : 0 < n) hT (by omega : 0 < q)
          α (effectiveLabels hT η r) U) *
        entropy β (physicalCutCoefficient (by omega : 0 < n) hT (by omega : 0 < q)
          α (effectiveLabels hT η r) U)
        ∂Measure.pi (fun _ : GateIndex n T => μ) := by
  let C := cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis (by omega : 0 < n) hT)
    (initialAmplitude (by omega : 0 < q) α) outputCut
  have hC := measurable_cutTrajectoryCoefficient (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
  have hMass := integrable_cutTrajectory_mass (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ))
    (initialAmplitude_mass (by omega : 0 < q) α hα)
  have hi := weighted_entropy_integrable
    ((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count)
    (by have := half_register_dimension hn hq; omega : 0 < Fintype.card (Fin n → Fin q)) hβ C hC hMass
  have hD : Measurable (fun ω => ENNReal.ofReal (hsSq (C ω))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).ennreal_ofReal
  have hfinite : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count,
      ENNReal.ofReal (hsSq (C ω)) < ⊤ := Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  unfold renyiMean
  rw [← cutCoefficientBornMeasure_eq (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut]
  change (∫ ω, entropy β (C ω) ∂coefficientBornMeasure _ C) = _
  rw [coefficientBornMeasure, integral_withDensity_eq_integral_toReal_smul hD hfinite]
  simp only [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul]
  rw [integral_prod _ hi]
  simp only [integral_count]
  have hmap := (scheduledGateArray_preserving (n := n) (T := T) μ).integral_comp'
    (fun U => ∑ r : Record q (scheduledMask hT η), hsSq (C (U, r)) * entropy β (C (U, r)))
  rw [← hmap]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [← (effectiveRecordEquiv hT η).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only [C]
  rw [scheduledCutCoefficient_eq]

theorem rawRenyiMean_eq (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) {β : ℝ≥0∞} (hβ : 0 < β) :
    rawRenyiMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η β =
      renyiMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η β := by
  rw [renyiMean_eq_effective_sum μ hn hT hq α hα η hβ]
  unfold rawRenyiMean
  apply integral_congr_ae
  filter_upwards [] with U
  exact literal_record_sum_exact hn hT (by omega) η U (initialAmplitude (by omega : 0 < q) α)
    (fun C => hsSq (cutCoefficients outputCut C) * entropy β (cutCoefficients outputCut C))
    (by dsimp only; rw [hsSq_cutCoefficients]; simp [hsSq, Research.BornConservation.bornWeight])

/-- Exact original raw trajectories, for every positive finite order,
order one and order infinity. -/
theorem rawRenyiMean_dominates_minEntropy (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) {β : ℝ≥0∞} (hβ : 0 < β) :
    rawEntropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η ≤
      rawRenyiMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η β := by
  rw [rawEntropyMean_eq μ hn hT hq α hα η, rawRenyiMean_eq μ hn hT hq α hα η hβ]
  exact mean_dominates_minEntropy μ hn hT hq α hα η hβ

variable [μ.IsMulLeftInvariant]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include ν in
/-- The paper's full entropy family, on literal raw Born trajectories and
original masks, follows from the complete spectral theorem. -/
theorem literal_raw_renyi_volume_law (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    {β : ℝ≥0∞} (hβ : 0 < β) :
    (Real.log (4 / 3 : ℝ) / 3) * (2 * n : ℕ) - Real.log 66 ≤
      ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        rawRenyiMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η β := by
  apply (literal_raw_minEntropy_volume_law μ ν hn hT hq hp0 hp1 α hα).trans
  apply Finset.sum_le_sum
  intro η _
  apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg (fun _ => p)
    (fun _ => hp0) (fun _ => by linarith) η)
  exact rawRenyiMean_dominates_minEntropy μ hn (by omega) hq α hα η hβ

omit [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)] in
/-- Canonical normalized Haar gates, all original masks and literal
Born records, every positive Renyi order including one and infinity. -/
theorem haar_renyi_volume_law (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    {β : ℝ≥0∞} (hβ : 0 < β) :
    (Real.log (4 / 3 : ℝ) / 3) * (2 * n : ℕ) - Real.log 66 ≤
      ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        rawRenyiMean Research.QuantumUnitaryHaar.normalizedHaar
          (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η β := by
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ) := borel _
  letI : BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ) := ⟨rfl⟩
  exact literal_raw_renyi_volume_law Research.QuantumUnitaryHaar.normalizedHaar
    Research.QuantumUnitaryHaar.normalizedHaar hn hT hq hp0 hp1 α hα hβ

omit [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)] in
/-- The explicit von Neumann corollary, with the source's coefficient
log(2)/64 and size threshold 128; the proved time threshold is T ≥ L/2. -/
theorem haar_vonNeumann_explicit (hL : 128 ≤ 2 * n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1) :
    (Real.log 2 / 64) * (2 * n : ℕ) ≤
      ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        rawRenyiMean Research.QuantumUnitaryHaar.normalizedHaar
          (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η 1 := by
  exact (Research.QuantumFiniteEntropy.explicit_entropy_coefficient hL).trans
    (haar_renyi_volume_law (by omega) hT hq hp0 hp1 α hα (by norm_num : (0 : ℝ≥0∞) < 1))

end Research.QuantumPRLRenyi
