import Research.QuantumTemporalBorn
import Research.QuantumRawMeasure
import Research.QuantumEncoderSelection

/-!
# Actual preselected-encoder temporal mean

The independent encoder, original site-time Bernoulli mask and original
local Haar gates are integrated in their actual product law. The exact
literal raw-history Born deviation equals the already bounded graph mean.
-/

namespace Research.QuantumTemporalEncoderAverage

open scoped BigOperators Matrix
open MeasureTheory
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumBrickworkChronology
open Research.QuantumRawInstrument Research.QuantumRawObservables Research.QuantumRawMeasure
open Research.QuantumCutCore Research.BornConservation Research.QuantumChannel
open Research.QuantumEncoderLaw Research.QuantumTemporalBorn
open Research.QuantumTemporalDecoupling Research.QuantumTemporalMaskAverage
open Research.QuantumEncoderSelection Research.TemporalCore

variable {n T q d : ℕ}

/-- Compression on the untouched Bell reference commutes with every
actual raw layer. Thus its error is exactly the true encoded Born mean. -/
theorem rawMeanDeviation_eq_physical_sum (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (hQ : 0 < Fintype.card (Fin (2 * n) → Fin q)) (hd : 0 < d)
    (σ : RawMask n T) (U : RawGates n T q)
    (P : Matrix (Fin d) (Fin (2 * n) → Fin q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) :
    rawMeanDeviation (by omega : 0 < n) hT P V (σ, U) T =
      ∑ r : EffectiveRecord q hT σ,
        physicalError (by omega : 0 < n) hT σ r P (U, V) := by
  unfold rawMeanDeviation
  rw [meanTraceDeviation_effective hn hT hq]
  apply Finset.sum_congr rfl
  intro r _
  rw [← compressedBell_eq_encodedInput hQ hd, physicalAmplitude_left_mul]
  exact (haar_compressed_reference_error
    (physicalBellTrajectory (by omega : 0 < n) hT σ r U) P V).symm

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Complete equality of the physical endpoint and the graph quantity,
with all scalar factors, all original raw records and both Haar laws fixed. -/
theorem original_terminal_mean_eq_rawMaskMean
    (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 < d) (hdq : d ≤ Fintype.card (Fin (2 * n) → Fin q))
    (P : Matrix (Fin d) (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫ z : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ × RawSchedule n T q,
      rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T) P z.1 z.2 T
        ∂ν.prod (rawScheduleLaw μ p)) =
      rawMaskMean μ ν (by omega : 0 < T) p P := by
  classical
  letI := rawScheduleLaw_probability (n := n) (T := T) μ hp0 hp1
  have hQ := physical_register_dimension hn hq
  have hf := integrable_rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T)
    P ν (rawScheduleLaw μ p) hd hP T
  have hσ (σ : RawMask n T) : Integrable
      (fun z : RawGates n T q × Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
        rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T) P z.2 (σ, z.1) T)
      ((Measure.pi (fun _ : GateIndex n T => μ)).prod ν) := by
    have hmap : Measurable (fun z : RawGates n T q ×
        Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ => (z.2, (σ, z.1))) :=
      measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    have hm := (measurable_rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T) P T).comp' hmap
    apply (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (rawMeanDeviation_nonneg _ _ P _ _ T)]
    exact rawMeanDeviation_le_two _ _ P hd hP _ _ T
  rw [integral_encoder_rawSchedule μ ν hp0 hp1 _ hf hσ]
  unfold rawMaskMean
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [effectiveLabelMean_eq_physicalMean μ ν (by omega : 0 < n)
    (by omega : 0 < T) (by omega : 0 < q)]
  calc
    _ = ∫ z : RawGates n T q × Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ,
      ∑ r : EffectiveRecord q (by omega : 0 < T) σ,
        physicalError (by omega : 0 < n) (by omega : 0 < T) σ r P z
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z =>
        rawMeanDeviation_eq_physical_sum hn (by omega) (by omega) (by omega) hd σ z.1 P z.2)
    _ = _ := by
      apply integral_finset_sum
      intro r _
      have hi := (temporalError_integrable μ ν hn hT hq hQ
        (by simpa using hd) (by simpa using hdq)
        (effectiveLabels (by omega : 0 < T) σ r) P hP).const_mul
        (Fintype.card (EffectiveRecord q (by omega : 0 < T) σ) : ℝ)⁻¹
      exact hi.congr (Filter.Eventually.of_forall
        (effective_temporalError_eq (by omega : 0 < n) (by omega : 0 < T)
          (by omega : 0 < q) σ r P))

/-- Terminal actual raw Born deviation for an encoder chosen independently
of every original mask, gate and measurement outcome. -/
theorem original_terminal_mean_bound
    (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (hd : 0 < d) (hdq : d ≤ Fintype.card (Fin (2 * n) → Fin q))
    (P : Matrix (Fin d) (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫ z : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ × RawSchedule n T q,
      rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T) P z.1 z.2 T
        ∂ν.prod (rawScheduleLaw μ p)) ≤
      Real.sqrt d *
        (Real.exp (Research.Constants.K q p * (T + 1) * Research.Constants.theta q p ^ (2 * n)) - 1) := by
  rw [original_terminal_mean_eq_rawMaskMean μ ν hn hT hq hp0 (by linarith) hd hdq P hP]
  simpa only [Fintype.card_fin] using
    rawMaskMean_bound μ ν hn hT hq hp0 hp1 (by simpa using hd) (by simpa using hdq) P hP

end Research.QuantumTemporalEncoderAverage
