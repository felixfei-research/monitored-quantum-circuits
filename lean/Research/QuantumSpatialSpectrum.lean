import Research.QuantumSpatialBorn
import Research.QuantumScheduledLaw
import Research.QuantumRawObservables

/-!
# Actual original-trajectory half-chain spectral estimate

The spectral transfer is instantiated with the real product-input circuit,
the actual output-half coordinate cut and the original physical Born law.
The raw site-time records are related by the proved literal circuit Kraus
identity, including all inconsistent zero-probability records.
-/

namespace Research.QuantumSpatialSpectrum

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumInstrumentTransfer
open Research.QuantumSpectralBorn
open Research.QuantumVertexRegister (GateIndex)
open Research.BrickworkMasks Research.BrickworkRecords Research.QuantumBrickworkChronology
open Research.QuantumScheduledLaw Research.QuantumRawLayerEvolution Research.QuantumRawObservables
open Research.QuantumSpatialChronology Research.QuantumSpatialBorn Research.QuantumSpatialDecoupling
open Research.TemporalCore Research.Constants

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ}

local instance scheduledRecordMeasurable (hT : 0 < T) (η : Opportunity (2 * n) T → Bool) :
    MeasurableSpace (Record q (scheduledMask hT η)) := ⊤
local instance scheduledRecordSingleton (hT : 0 < T) (η : Opportunity (2 * n) T → Bool) :
    MeasurableSingletonClass (Record q (scheduledMask hT η)) := ⟨fun _ => trivial⟩

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

omit [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] in
theorem scheduledCutCoefficient_eq (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT η) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis hn hT)
      (initialAmplitude hq α) outputCut (scheduledGateArray U, effectiveRecordEquiv hT η r) =
      physicalCutCoefficient hn hT hq α (effectiveLabels hT η r) U := by
  unfold cutTrajectoryCoefficient physicalCutCoefficient
  rw [physicalAmplitude_scheduled]

noncomputable def spectralMean (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool) (R : ℕ) : ℝ :=
  ∫ ω, conditionalSchmidtMass
    (cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis hn hT)
      (initialAmplitude hq α) outputCut ω) R
    ∂bornJoint (scheduledMask hT η) (circuitBasis hn hT) (initialAmplitude hq α)
      (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ))

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {d : ℕ}

omit [μ.IsMulLeftInvariant] in
/-- The actual outer Haar/Born trace error is exactly the already bounded
original spatial graph's label mean. Every coordinate change and scalar
normalization has been proved pointwise. -/
theorem physical_error_integral_eq_recordMean
    (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) (hd : 0 < d)
    (P : Matrix (Fin d) (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫ z : (GateArray q (Fintype.card (GateIndex n T)) ×
        Record q (scheduledMask hT η)) × Matrix.unitaryGroup (Fin n → Fin q) ℂ,
      traceNorm (Research.HaarCompression.haarCompression P
        (physicalMarginal (cutTrajectoryCoefficient (scheduledMask hT η)
          (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α)
          outputCut z.1)) z.2)
        ∂((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count).prod ν) =
      recordMean μ ν hT (by omega : 0 < q) α η P := by
  let C := cutTrajectoryCoefficient (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
  have hC := measurable_cutTrajectoryCoefficient (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
  have hψ := initialAmplitude_mass (by omega : 0 < q) α hα
  have hMass := integrable_cutTrajectory_mass (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) hψ
  have hi := integrable_compression_trace_error_prod ν
    ((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count)
    (by have := half_register_dimension hn hq; omega : 0 < Fintype.card (Fin n → Fin q))
    hd P hP C hC hMass
  rw [integral_scheduled_records μ ν hT η _ hi, recordMean_eq_physical_sum μ ν (by omega)]
  apply Finset.sum_congr rfl
  intro r _
  apply integral_congr_ae
  filter_upwards [] with z
  dsimp only [C]
  rw [scheduledCutCoefficient_eq]
  rfl

omit [μ.IsMulLeftInvariant] in
/-- The deterministic spectral transfer now applies to the actual
half-chain trajectory, under its original gate/record Born law. -/
theorem spectralMean_le_recordMean (hn : 2 ≤ n) (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) (hd : 0 < d)
    (P : Matrix (Fin d) (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) (R : ℕ) :
    spectralMean μ (by omega : 0 < n) hT (by omega : 0 < q) α η R ≤
      (R : ℝ) / d + recordMean μ ν hT (by omega : 0 < q) α η P / 2 := by
  have ht := physical_cut_born_averaged_spectral_transfer (scheduledMask hT η)
    (circuitBasis (by omega : 0 < n) hT) (initialAmplitude (by omega : 0 < q) α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) ν
    (initialAmplitude_mass (by omega : 0 < q) α hα)
    (by have := half_register_dimension hn hq; omega : 0 < Fintype.card (Fin n → Fin q))
    hd P hP R
  rw [physical_error_integral_eq_recordMean μ ν hn hT hq α hα η hd P hP] at ht
  exact ht

include ν in
/-- The full spectral inequality before optimizing the integer compression
dimension. It is averaged over the original elementary masks and the real
conditional Born trajectories of the product-input circuit. -/
theorem original_mask_spectral_bound (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hd : 0 < d) (hdq : d ≤ q ^ n)
    (P : Matrix (Fin d) (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) (R : ℕ) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      spectralMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        (R : ℝ) / d + (K q p / 2) * Real.sqrt d * theta q p ^ n := by
  have hDA : Fintype.card (Fin d) ≤ Fintype.card (Fin n → Fin q) := by
    simpa only [Fintype.card_fin, Fintype.card_fun] using hdq
  have he := raw_mask_spatial_decoupling μ ν hn hT hq hp0 hp1 α hα
    (half_register_dimension hn hq) (by simpa using hd) hDA P hP
  calc
    _ ≤ ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        ((R : ℝ) / d + recordMean μ ν (by omega : 0 < T) (by omega : 0 < q) α η P / 2) := by
      apply Finset.sum_le_sum
      intro η _
      exact mul_le_mul_of_nonneg_left
        (spectralMean_le_recordMean μ ν hn (by omega) hq α hα η hd P hP R)
        (maskMass_nonneg (fun _ => p) (fun _ => hp0) (fun _ => by linarith) η)
    _ = (R : ℝ) / d +
        (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
          recordMean μ ν (by omega : 0 < T) (by omega : 0 < q) α η P) / 2 := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, maskMass_sum_one, one_mul]
      simp only [Finset.sum_div, mul_div_assoc]
    _ ≤ (R : ℝ) / d + (K q p * Real.sqrt (Fintype.card (Fin d)) * theta q p ^ n) / 2 :=
      add_le_add_left (div_le_div_of_nonneg_right he (by norm_num)) _
    _ = _ := by simp only [Fintype.card_fin]; ring

end Research.QuantumSpatialSpectrum
