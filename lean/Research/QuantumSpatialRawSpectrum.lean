import Research.QuantumSpatialSpectrum
import Research.QuantumCoordinateCoisometry

/-!
# Literal original after-layer Born spectral expectation

The observable here is evaluated on the literal raw layer evolution. Each
original outcome record appears with its actual squared-amplitude Born
weight. The exact raw/effective operator theorem and Haar schedule
bijection identify this expectation with the one bounded spectrally.
-/

namespace Research.QuantumSpatialRawSpectrum

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure
open Research.QuantumCutCore Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn
open Research.QuantumVertexRegister (GateIndex)
open Research.BrickworkMasks Research.BrickworkRecords Research.QuantumBrickworkChronology
open Research.QuantumScheduledLaw Research.QuantumRawLayerEvolution Research.QuantumRawObservables
open Research.QuantumSpatialChronology Research.QuantumSpatialBorn Research.QuantumSpatialSpectrum
open Research.TemporalCore Research.Constants Research.QuantumCoordinateCoisometry

variable {n T q : ℕ}
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

noncomputable def literalCutCoefficient (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool)
    (r : RawRecord q η) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    Matrix ((Fin (2 * n) → Fin q) × (Fin n → Fin q)) (Fin n → Fin q) ℂ :=
  cutCoefficients outputCut
    (literalLayerAmplitude hn hT η r U (initialAmplitude hq α) T)

noncomputable def rawSpectralMean (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool) (R : ℕ) : ℝ :=
  ∫ U, ∑ r : RawRecord q η, hsSq (literalCutCoefficient hn hT hq α η r U) *
    conditionalSchmidtMass (literalCutCoefficient hn hT hq α η r U) R
    ∂Measure.pi (fun _ : GateIndex n T => μ)

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]

/-- The actual scheduled Born mean is exactly the original independent
physical-gate average of the homogeneous half-chain spectral mass. -/
theorem spectralMean_eq_effective_sum (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) (R : ℕ) :
    spectralMean μ hn hT hq α η R =
      ∫ U, ∑ r : EffectiveRecord q hT η,
        schmidtMass (physicalCutCoefficient hn hT hq α (effectiveLabels hT η r) U) R
        ∂Measure.pi (fun _ : GateIndex n T => μ) := by
  letI : MeasurableSpace (Record q (scheduledMask hT η)) := ⊤
  letI : MeasurableSingletonClass (Record q (scheduledMask hT η)) := ⟨fun _ => trivial⟩
  let C := cutTrajectoryCoefficient (scheduledMask hT η) (circuitBasis hn hT)
    (initialAmplitude hq α) outputCut
  have hC := measurable_cutTrajectoryCoefficient (scheduledMask hT η)
    (circuitBasis hn hT) (initialAmplitude hq α) outputCut
  have hMass := integrable_cutTrajectory_mass (scheduledMask hT η)
    (circuitBasis hn hT) (initialAmplitude hq α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ))
    (initialAmplitude_mass hq α hα)
  have hi := integrable_schmidtMass
    ((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count)
    C hC hMass R
  unfold spectralMean
  rw [physical_cut_spectral_expectation, integral_prod _ hi]
  simp only [integral_count]
  have hmap := (scheduledGateArray_preserving (n := n) (T := T) μ).integral_comp'
    (fun U => ∑ r : Record q (scheduledMask hT η), schmidtMass (C (U, r)) R)
  rw [← hmap]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [← (effectiveRecordEquiv hT η).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only [C]
  rw [scheduledCutCoefficient_eq]

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] in
private theorem cut_schmidtMass_zero (R : ℕ) :
    schmidtMass (cutCoefficients (outputCut (n := n) (q := q))
      (0 : Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ)) R = 0 := by
  have hz : hsSq (cutCoefficients (outputCut (n := n) (q := q))
      (0 : Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ)) = 0 := by
    rw [hsSq_cutCoefficients]
    simp [hsSq, Research.BornConservation.bornWeight]
  exact le_antisymm ((schmidtMass_le_hsSq _ R).trans_eq hz) (schmidtMass_nonneg _ R)

/-- Exact equality with the literal original site-time Born ensemble,
including the zero contribution of every inconsistent repeated record. -/
theorem rawSpectralMean_eq (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) (R : ℕ) :
    rawSpectralMean μ (by omega : 0 < n) hT hq α η R =
      spectralMean μ (by omega : 0 < n) hT hq α η R := by
  rw [spectralMean_eq_effective_sum μ (by omega) hT hq α hα η R]
  unfold rawSpectralMean
  simp_rw [born_weight_conditionalSchmidtMass]
  apply integral_congr_ae
  filter_upwards [] with U
  exact literal_record_sum_exact hn hT hq η U (initialAmplitude hq α)
    (fun C => schmidtMass (cutCoefficients outputCut C) R) (cut_schmidtMass_zero R)

theorem spectralMean_le_one (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (η : Opportunity (2 * n) T → Bool) (R : ℕ) :
    spectralMean μ hn hT hq α η R ≤ 1 := by
  letI : MeasurableSpace (Record q (scheduledMask hT η)) := ⊤
  letI : MeasurableSingletonClass (Record q (scheduledMask hT η)) := ⟨fun _ => trivial⟩
  have hψ := initialAmplitude_mass hq α hα
  letI := bornJoint_isProbability (scheduledMask hT η) (circuitBasis hn hT)
    (initialAmplitude hq α) (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) hψ
  have hi := integrable_physical_cut_spectral_mass (scheduledMask hT η)
    (circuitBasis hn hT) (initialAmplitude hq α) outputCut
    (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) hψ R
  calc
    _ ≤ ∫ _ω, (1 : ℝ) ∂bornJoint (scheduledMask hT η) (circuitBasis hn hT)
        (initialAmplitude hq α)
        (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) :=
      integral_mono hi (integrable_const 1) (fun _ => conditionalSchmidtMass_le_one _ R)
    _ = 1 := by simp

/-- The normalized top-R mass is at most one in the original raw Born
ensemble; mask and trajectory normalization are both actual identities. -/
theorem literal_raw_spectral_mean_le_one (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1) (R : ℕ) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) hT hq α η R) ≤ 1 := by
  calc
    _ ≤ ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η * 1 := by
      apply Finset.sum_le_sum
      intro η _
      apply mul_le_mul_of_nonneg_left _ (maskMass_nonneg (fun _ => p) (fun _ => hp0) (fun _ => hp1) η)
      rw [rawSpectralMean_eq μ hn hT hq α hα]
      exact spectralMean_le_one μ (by omega) hT hq α hα η R
    _ = 1 := by simp only [mul_one, maskMass_sum_one]

variable [μ.IsMulLeftInvariant]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {d : ℕ}

include ν in
/-- Original literal monitored trajectories satisfy the physical all-R
half-chain spectral estimate for every admissible compression dimension.
No graph/Born, mask, record, geometry or norm premise remains. -/
theorem literal_raw_born_spectral_bound (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hd : 0 < d) (hdq : d ≤ q ^ n)
    (P : Matrix (Fin d) (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) (R : ℕ) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        (R : ℝ) / d + (K q p / 2) * Real.sqrt d * theta q p ^ n := by
  calc
    _ = ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        spectralMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R := by
      apply Finset.sum_congr rfl
      intro η _
      rw [rawSpectralMean_eq μ hn (by omega) (by omega) α hα η R]
    _ ≤ _ := original_mask_spectral_bound μ ν hn hT hq hp0 hp1 α hα hd hdq P hP R


include ν in
/-- All admissible integer compression dimensions are available through
an explicitly constructed coisometry on the physical output-half basis. -/
theorem literal_raw_spectral_all_dimensions (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hd : 0 < d) (hdq : d ≤ q ^ n) (R : ℕ) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        (R : ℝ) / d + (K q p / 2) * Real.sqrt d * theta q p ^ n := by
  have hDA : d ≤ Fintype.card (Fin n → Fin q) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hdq
  exact literal_raw_born_spectral_bound μ ν hn hT hq hp0 hp1 α hα hd hdq
    (coordinateCoisometry hDA) (coordinateCoisometry_rows hDA) R

end Research.QuantumSpatialRawSpectrum
