import Research.QuantumRawPurification

/-!
# Literal mixed-state purification process

The initial physical density is exactly I/q^L. Each original raw layer
updates it by its actual full-site measurement Kraus matrix. Its trace
is the exact original Born record probability, and its normalized largest
eigenvalue agrees with the already bounded Bell-purified process.
-/

namespace Research.QuantumRawMixedState

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.BornConservation Research.InstrumentTree Research.QuantumCutCore
open Research.QuantumEncoderLaw Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn
open Research.QuantumRawInstrument Research.QuantumEncoderSelection Research.QuantumRawMeasure
open Research.QuantumReferencePurification Research.QuantumPurificationRegularity
open Research.QuantumPurification Research.QuantumRawPurification Research.SpectralKyFan
open Research.HaarChoiCore Research.QuantumMemoryRates Research.QuantumUnitaryHaar

variable {n T q : ℕ}

noncomputable def rawMixedDensity (hn : 0 < n) (hT : 0 < T) (x : RawSchedule n T q) :
    (t : ℕ) → History (RawLayerLabel q x.1) t → Mat (PhysicalBasis n q)
  | 0, _ => (Fintype.card (PhysicalBasis n q) : ℝ)⁻¹ • (1 : Mat (PhysicalBasis n q))
  | t + 1, (h, a) => rawLayerInstrument.{0} hn hT x.1 x.2 t h a *
      rawMixedDensity hn hT x t h * (rawLayerInstrument.{0} hn hT x.1 x.2 t h a).conjTranspose

private theorem bellOn_physicalMarginal {Q : Type*} [Fintype Q] [DecidableEq Q] :
    physicalMarginal (bellOn (n := Q)) =
      (Fintype.card Q : ℝ)⁻¹ • (1 : Mat Q) := by
  have ht : (bellOn (n := Q)).transpose = bellOn := by simp [bellOn]
  calc
    _ = reference (bellOn (n := Q)) := by simpa only [ht] using physicalMarginal_transpose (bellOn (n := Q))
    _ = _ := by
      rw [bellOn_reference]
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul, div_eq_mul_inv]

/-- Equality with the independently defined mixed-density recursion,
not merely equality between two names for a purification amplitude. -/
theorem rawMixedDensity_eq_physicalMarginal (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) :
    rawMixedDensity hn hT x t h =
      physicalMarginal (amplitude bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t h) := by
  induction t with
  | zero => exact bellOn_physicalMarginal.symm
  | succ t ih =>
    rcases h with ⟨h, a⟩
    rw [rawMixedDensity, amplitude, physicalMarginal_branch, ih]

noncomputable def rawMixedBornWeight (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) : ℝ :=
  realTrace (rawMixedDensity hn hT x t h)

theorem rawMixedBornWeight_eq (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) :
    rawMixedBornWeight hn hT x t h =
      bornWeight (amplitude bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t h) := by
  rw [rawMixedBornWeight, rawMixedDensity_eq_physicalMarginal, physicalMarginal_realTrace]
  rfl

noncomputable def rawMixedConditionalState (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) : Mat (PhysicalBasis n q) :=
  (rawMixedBornWeight hn hT x t h)⁻¹ • rawMixedDensity hn hT x t h

theorem rawMixedConditionalState_eq (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) :
    rawMixedConditionalState hn hT x t h =
      normalizedPhysicalMarginal (amplitude bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t h) := by
  rw [rawMixedConditionalState, rawMixedBornWeight_eq, rawMixedDensity_eq_physicalMarginal]
  rfl

theorem rawMixedConditionalState_posSemidef (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) :
    (rawMixedConditionalState hn hT x t h).PosSemidef := by
  rw [rawMixedConditionalState_eq]
  exact normalizedPhysicalMarginal_posSemidef _

noncomputable def rawMixedLargest (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) : ℝ :=
  kyFan (rawMixedConditionalState hn hT x t h)
    (rawMixedConditionalState_posSemidef hn hT x t h)
    (min 1 (Fintype.card (PhysicalBasis n q))) (min_le_right _ _)

theorem rawMixedLargest_eq (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) :
    rawMixedLargest hn hT x t h =
      referenceTrajectoryLargest bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t h := by
  unfold rawMixedLargest
  simp only [rawMixedConditionalState_eq]
  exact (referenceLargest_eq_physical _).symm

noncomputable def rawMixedHitProbability (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (a : ℝ) (N : ℕ) : ℝ :=
  hitMass (rawMixedBornWeight hn hT x) (rawMixedLargest hn hT x) a N

theorem rawMixedHitProbability_eq (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (a : ℝ) (N : ℕ) :
    rawMixedHitProbability hn hT x a N = rawHitProbability hn hT x a N := by
  unfold rawMixedHitProbability rawHitProbability referenceHitProbability
  congr 1
  · funext t h
    exact rawMixedBornWeight_eq hn hT x t h
  · funext t h
    exact rawMixedLargest_eq hn hT x t h

section Manuscript

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

/-- Slow purification of the literal maximally mixed physical state under
the original masks, gates, and raw Born measurement records. -/
theorem literal_mixed_slow_purification (hL : 128 ≤ 2 * n) (hT : 2 ≤ T)
    (hTH : T ≤ horizon (2 * n)) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    (∫ x, rawMixedHitProbability (by omega : 0 < n) (by omega : 0 < T) x
      ((2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64)) T ∂rawScheduleLaw μ p) ≤
        purificationRate (2 * n) := by
  simpa only [rawMixedHitProbability_eq] using
    literal_raw_slow_purification μ hL hT hTH hq hp0 hp1

end Manuscript

end Research.QuantumRawMixedState
