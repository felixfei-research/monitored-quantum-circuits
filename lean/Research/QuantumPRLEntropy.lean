import Research.QuantumMinEntropy
import Research.QuantumPRLSpectrum

/-!
# Literal monitored-circuit min-entropy volume law

The logarithm is evaluated on the actual normalized half-chain marginal,
then averaged with the original raw Born weights and original masks.
A proved finite spectral lower bound supplies every regularity condition.
-/

namespace Research.QuantumPRLEntropy

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure
open Research.QuantumCutCore Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn
open Research.QuantumMinEntropy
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

private theorem weighted_minEntropy_integrable {Ω R A : Type*}
    [MeasurableSpace Ω] [Fintype R] [Fintype A] [DecidableEq A]
    (μ : Measure Ω) (hA : 0 < Fintype.card A) (C : Ω → Matrix R A ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) :
    Integrable (fun ω => hsSq (C ω) * minEntropy (C ω)) μ := by
  have hm : Measurable (fun ω => hsSq (C ω) * minEntropy (C ω)) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).mul (measurable_minEntropy.comp hC)
  apply (hMass.mul_const (Real.log (Fintype.card A))).mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (mul_nonneg (hsSq_nonneg _) (minEntropy_nonneg _))]
  exact mul_le_mul_of_nonneg_left (minEntropy_le_log_card hA _) (hsSq_nonneg _)

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

noncomputable def entropyMean (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool) : ℝ :=
  ∫ ω, minEntropy (cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis hn hT)
      (initialAmplitude hq α) outputCut ω)
    ∂bornJoint (scheduledMask hT η) (circuitBasis hn hT) (initialAmplitude hq α)
      (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ))

noncomputable def rawEntropyMean (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool) : ℝ :=
  ∫ U, ∑ r : RawRecord q η, hsSq (literalCutCoefficient hn hT hq α η r U) *
    minEntropy (literalCutCoefficient hn hT hq α η r U)
    ∂Measure.pi (fun _ : GateIndex n T => μ)

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]

theorem entropyMean_tangent (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) {δ : ℝ} (hδ : 0 < δ) :
    -Real.log δ + 1 - spectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η 1 / δ ≤
      entropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η := by
  have hψ := initialAmplitude_mass (by omega : 0 < q) α hα
  have hC := measurable_cutTrajectoryCoefficient (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
  have hMass := integrable_cutTrajectory_mass (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) hψ
  have hmass := integral_cutTrajectory_mass (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) hψ
  have ht := born_minEntropy_tangent
    ((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count)
    (by have := half_register_dimension hn hq; omega : 0 < Fintype.card (Fin n → Fin q))
    _ hC hMass hmass hδ
  rw [cutCoefficientBornMeasure_eq] at ht
  exact ht

theorem entropyMean_eq_effective_sum (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) :
    entropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η =
      ∫ U, ∑ r : EffectiveRecord q hT η,
        hsSq (physicalCutCoefficient (by omega : 0 < n) hT (by omega : 0 < q)
          α (effectiveLabels hT η r) U) *
        minEntropy (physicalCutCoefficient (by omega : 0 < n) hT (by omega : 0 < q)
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
  have hi := weighted_minEntropy_integrable
    ((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count)
    (by have := half_register_dimension hn hq; omega : 0 < Fintype.card (Fin n → Fin q)) C hC hMass
  have hD : Measurable (fun ω => ENNReal.ofReal (hsSq (C ω))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).ennreal_ofReal
  have hfinite : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count,
      ENNReal.ofReal (hsSq (C ω)) < ⊤ := Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  unfold entropyMean
  rw [← cutCoefficientBornMeasure_eq (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut]
  change (∫ ω, minEntropy (C ω) ∂coefficientBornMeasure _ C) = _
  rw [coefficientBornMeasure, integral_withDensity_eq_integral_toReal_smul hD hfinite]
  simp only [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul]
  rw [integral_prod _ hi]
  simp only [integral_count]
  have hmap := (scheduledGateArray_preserving (n := n) (T := T) μ).integral_comp'
    (fun U => ∑ r : Record q (scheduledMask hT η), hsSq (C (U, r)) * minEntropy (C (U, r)))
  rw [← hmap]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [← (effectiveRecordEquiv hT η).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only [C]
  rw [scheduledCutCoefficient_eq]

theorem rawEntropyMean_eq (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) :
    rawEntropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η =
      entropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η := by
  rw [entropyMean_eq_effective_sum μ hn hT hq α hα η]
  unfold rawEntropyMean
  apply integral_congr_ae
  filter_upwards [] with U
  exact literal_record_sum_exact hn hT (by omega) η U (initialAmplitude (by omega : 0 < q) α)
    (fun C => hsSq (cutCoefficients outputCut C) * minEntropy (cutCoefficients outputCut C))
    (by dsimp only; rw [hsSq_cutCoefficients]; simp [hsSq, Research.BornConservation.bornWeight])

/-- The exact logarithm bound after the original mask average. The only
input bound is the actual top-one Born expectation, not a surrogate norm. -/
theorem raw_minEntropy_of_spectral_bound (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hmax : (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η 1) ≤ δ) :
    -Real.log δ ≤ ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawEntropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η := by
  have ht : (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      (-Real.log δ + 1 - rawSpectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η 1 / δ)) ≤
      ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        rawEntropyMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η := by
    apply Finset.sum_le_sum
    intro η _
    apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg (fun _ => p) (fun _ => hp0) (fun _ => hp1) η)
    rw [rawEntropyMean_eq μ hn hT hq α hα, rawSpectralMean_eq μ hn hT (by omega) α hα]
    exact entropyMean_tangent μ hn hT hq α hα η hδ
  have he : (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      (-Real.log δ + 1 - rawSpectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η 1 / δ)) =
      -Real.log δ + 1 -
        (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
          rawSpectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η 1) / δ := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, maskMass_sum_one, one_mul]
    simp only [Finset.sum_div, mul_div_assoc]
  rw [he] at ht
  have hh : (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η 1) / δ ≤ 1 :=
    (div_le_one hδ).mpr hmax
  linarith

private theorem numerical_log_identity (n : ℕ) :
    -Real.log (66 * ((3 / 4 : ℝ) ^ (2 * n)) ^ (1 / (3 : ℝ))) =
      (Real.log (4 / 3 : ℝ) / 3) * (2 * n : ℕ) - Real.log 66 := by
  have hpos : 0 < (3 / 4 : ℝ) ^ (2 * n) := pow_pos (by norm_num) _
  rw [Real.log_mul (by norm_num : (66 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hpos _).ne',
    Real.log_rpow hpos, Real.log_pow]
  have hi : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hi]
  ring

variable [μ.IsMulLeftInvariant]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include ν in
/-- The literal original monitored trajectories obey the numerical
min-entropy volume law, with the manuscript's exact slope and offset. -/
theorem literal_raw_minEntropy_volume_law (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1) :
    (Real.log (4 / 3 : ℝ) / 3) * (2 * n : ℕ) - Real.log 66 ≤
      ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        rawEntropyMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η := by
  have hRq : 1 ≤ q ^ n := by have := pow_pos (by omega : 0 < q) n; omega
  have hs := (literal_raw_numerical_spectrum μ ν hn hT hq hp0 hp1 α hα (by omega : 1 ≤ 1) hRq).trans
    (min_le_right _ _)
  simp only [Nat.cast_one, one_mul] at hs
  have ht := raw_minEntropy_of_spectral_bound μ hn (by omega) hq hp0 (by linarith)
    (by positivity : 0 < 66 * ((3 / 4 : ℝ) ^ (2 * n)) ^ (1 / (3 : ℝ))) α hα hs
  rwa [numerical_log_identity] at ht


omit [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)] in
/-- The numerical min-entropy volume law with the actual normalized Haar
law constructed, including the auxiliary compression measure. -/
theorem haar_minEntropy_volume_law (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1) :
    (Real.log (4 / 3 : ℝ) / 3) * (2 * n : ℕ) - Real.log 66 ≤
      ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        rawEntropyMean Research.QuantumUnitaryHaar.normalizedHaar
          (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η := by
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ) := borel _
  letI : BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ) := ⟨rfl⟩
  exact literal_raw_minEntropy_volume_law Research.QuantumUnitaryHaar.normalizedHaar
    Research.QuantumUnitaryHaar.normalizedHaar hn hT hq hp0 hp1 α hα

end Research.QuantumPRLEntropy
