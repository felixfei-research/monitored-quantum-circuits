import Research.QuantumTemporalMaskAverage
import Research.QuantumScheduledLaw
import Research.QuantumBrickworkBell
import Research.QuantumRawObservables
import Research.QuantumSpectralBorn

/-!
# Physical Born restoration of the temporal graph error

The exact graph coefficient, literal raw histories and projected physical
amplitude are the already identified objects. The auxiliary uniform label
factor cancels the calculated resource normalization before any averaging.
-/

namespace Research.QuantumTemporalBorn

open scoped BigOperators Matrix
open MeasureTheory
open Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure
open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumCylinderNetwork
open Research.QuantumBrickworkChronology Research.QuantumBrickworkBell
open Research.QuantumGraphRecords Research.QuantumRawInstrument Research.QuantumRawObservables
open Research.QuantumCutCore Research.QuantumTraceNorm Research.BornConservation
open Research.QuantumEncoderLaw Research.QuantumTemporalDecoupling
open Research.QuantumTemporalMaskAverage Research.QuantumSpectralBorn
open Research.QuantumInstrumentTransfer Research.TemporalCore

variable {n T q : ℕ}

abbrev PhysicalBasis (n q : ℕ) := Fin (2 * n) → Fin q

noncomputable def physicalBellTrajectory (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) : Mat (PhysicalBasis n q) :=
  physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
    (circuitLabels hn hT (effectiveLabels hT σ r)) bellOn
    (Fintype.card (GateIndex n T))

theorem reference_complex_smul {R Q : Type*} [Fintype Q]
    (c : ℂ) (C : Matrix R Q ℂ) : reference (c • C) = Complex.normSq c • reference C := by
  ext a b
  simp only [reference, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = (c * star c) * (C a z * star (C b z)) := by ring
    _ = _ := by rw [Complex.star_def, Complex.mul_conj]

theorem effective_recordCount (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ) :
    recordCount (circuitLabels hn hT (effectiveLabels hT σ r)) (Fintype.card (GateIndex n T)) =
      Fintype.card (EffectiveMeasured hT σ) := by
  classical
  rw [← measured_edges_eq_recordCount hn hT (effectiveLabels hT σ r)
    (fun i => effectiveLabels_reference hT σ r i)]
  unfold EffectiveMeasured
  rw [Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  unfold effectiveLabels
  split_ifs <;> rfl

/-- The original temporal graph network is the same physical reference
marginal, with precisely q^k from the actual measured outgoing edges. -/
theorem temporal_contraction_eq_reference (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    contractionMultilinear (graphCoefficient hT (effectiveLabels hT σ r))
        (fun g => choiEffect (U g).val) =
      (q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ) •
        reference (physicalBellTrajectory hn hT σ r U) := by
  rw [physical_contraction_eq_gram hq]
  have he : physicalCoefficient (graphCoefficient hT (effectiveLabels hT σ r)) U =
      rootDim q ^ recordCount (circuitLabels hn hT (effectiveLabels hT σ r))
        (Fintype.card (GateIndex n T)) • physicalBellTrajectory hn hT σ r U := by
    ext a b
    exact physicalCoefficient_effective_bell hn hT hq σ r U a b
  change reference (physicalCoefficient (graphCoefficient hT (effectiveLabels hT σ r)) U) = _
  rw [he, reference_complex_smul, map_pow, rootDim_normSq, effective_recordCount]

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def physicalError (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (P : Matrix D (PhysicalBasis n q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (PhysicalBasis n q) ℂ) : ℝ :=
  traceNorm (Research.HaarCompression.haarCompression P
    (reference (physicalBellTrajectory hn hT σ r z.1)) z.2)

theorem temporalError_eq_physicalError (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (P : Matrix D (PhysicalBasis n q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (PhysicalBasis n q) ℂ) :
    temporalError hT (effectiveLabels hT σ r) P z =
      (q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ) * physicalError hn hT σ r P z := by
  unfold temporalError temporalMatrix
  rw [temporal_contraction_eq_reference hn hT hq]
  have hl := ((compressionLinear P z.2).restrictScalars ℝ).map_smul
    ((q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ))
    (reference (physicalBellTrajectory hn hT σ r z.1))
  change Research.HaarCompression.haarCompression P
      ((q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ) •
        reference (physicalBellTrajectory hn hT σ r z.1)) z.2 =
    (q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ) •
      Research.HaarCompression.haarCompression P
        (reference (physicalBellTrajectory hn hT σ r z.1)) z.2 at hl
  rw [hl, traceNorm_real_smul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  rfl

theorem effective_temporalError_eq (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (P : Matrix D (PhysicalBasis n q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (PhysicalBasis n q) ℂ) :
    (Fintype.card (EffectiveRecord q hT σ) : ℝ)⁻¹ *
      temporalError hT (effectiveLabels hT σ r) P z = physicalError hn hT σ r P z := by
  rw [temporalError_eq_physicalError hn hT hq, effectiveRecord_card,
    Nat.cast_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hq))), one_mul]

section Averaging

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (PhysicalBasis n q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

omit [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem effectiveLabelMean_eq_physicalMean (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (P : Matrix D (PhysicalBasis n q) ℂ) :
    effectiveLabelMean μ ν hT σ P =
      ∑ r : EffectiveRecord q hT σ,
        ∫ z, physicalError hn hT σ r P z
          ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
  rw [effectiveLabelMean, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (effective_temporalError_eq hn hT hq σ r P)

/-- Restored physical mean temporal error under the original independent
site-time mask law, with no record-law, mass or normalization premise. -/
theorem physical_error_mean_bound (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (PhysicalBasis n q))
    (P : Matrix D (PhysicalBasis n q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∑ σ : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) σ *
      ∑ r : EffectiveRecord q (by omega : 0 < T) σ,
        ∫ z, physicalError (by omega : 0 < n) (by omega : 0 < T) σ r P z
          ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      Real.sqrt (Fintype.card D) *
        (Real.exp (Research.Constants.K q p * (T + 1) * Research.Constants.theta q p ^ (2 * n)) - 1) := by
  have h := rawMaskMean_bound μ ν hn hT hq hp0 hp1 hD hDA P hP
  simpa only [rawMaskMean, effectiveLabelMean_eq_physicalMean μ ν (by omega : 0 < n)
    (by omega : 0 < T) (by omega : 0 < q)] using h

end Averaging

end Research.QuantumTemporalBorn
