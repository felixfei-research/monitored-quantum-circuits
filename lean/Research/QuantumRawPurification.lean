import Research.QuantumTemporalEncoderAverage
import Research.QuantumPurificationRegularity
import Research.QuantumMemoryRates
import Research.QuantumCoordinateCoisometry
import Research.QuantumUnitaryHaar

/-!
# Slow purification in the literal original monitored circuit

The process starts from the maximally mixed physical state, represented
by its normalized Bell purification. Every raw site-time record is kept.
The threshold event concerns the actual largest physical eigenvalue at
any prefix, and its probability uses the original Born history weights.
-/

namespace Research.QuantumRawPurification

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.HaarChoiCore Research.BornConservation Research.InstrumentTree
open Research.QuantumCutCore Research.QuantumInstrumentTransfer Research.QuantumEncoderLaw
open Research.QuantumRawInstrument Research.QuantumRawMeasure Research.QuantumEncoderSelection
open Research.QuantumTemporalSpectralTransfer Research.QuantumReferencePurification
open Research.QuantumPurificationRegularity Research.QuantumTemporalEncoderAverage
open Research.QuantumSpectralBorn Research.QuantumMemoryRates Research.QuantumCoordinateCoisometry
open Research.QuantumUnitaryHaar Research.QuantumTracePrefix

variable {n T q : ℕ}

noncomputable def rawSpectrumMean (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t r : ℕ) : ℝ :=
  referenceSpectrumMean bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t r

noncomputable def rawHitProbability (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (a : ℝ) (N : ℕ) : ℝ :=
  referenceHitProbability bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) a N

private theorem physical_dimension_pos (hq : 0 < q) :
    0 < Fintype.card (PhysicalBasis n q) := by
  simp only [PhysicalBasis, Fintype.card_fun, Fintype.card_fin]
  exact pow_pos hq _

/-- The recorded spectral variable is the greatest actual eigenvalue of
the normalized physical density matrix, at every raw measurement prefix. -/
theorem rawLargest_is_physical_largest (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (x : RawSchedule n T q) (t : ℕ) (h : History (RawLayerLabel q x.1) t) :
    IsGreatest (Set.range (normalizedPhysicalMarginal_posSemidef
      (amplitude bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t h)).isHermitian.eigenvalues)
      (referenceTrajectoryLargest bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) t h) := by
  exact physicalLargest_isGreatest (physical_dimension_pos hq) _

theorem rawSpectrumMean_nonneg (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (t r : ℕ) : 0 ≤ rawSpectrumMean hn hT x t r :=
  referenceSpectrumMean_nonneg _ _ _ _

theorem rawSpectrumMean_le_one (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (x : RawSchedule n T q) (t r : ℕ) : rawSpectrumMean hn hT x t r ≤ 1 := by
  have h := referenceSpectrumMean_le_mass (bellOn (n := PhysicalBasis n q))
    (rawLayerInstrument.{0} hn hT x.1 x.2) t r
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k)
  exact h.trans_eq (bellOn_bornWeight (physical_dimension_pos hq))

theorem rawHitProbability_nonneg (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (a : ℝ) (N : ℕ) : 0 ≤ rawHitProbability hn hT x a N :=
  referenceHitProbability_nonneg _ _ _ _

theorem rawHitProbability_le_one (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (x : RawSchedule n T q) (a : ℝ) (N : ℕ) : rawHitProbability hn hT x a N ≤ 1 := by
  have h := referenceHitProbability_le_mass (bellOn (n := PhysicalBasis n q))
    (rawLayerInstrument.{0} hn hT x.1 x.2) a N
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k)
  exact h.trans_eq (bellOn_bornWeight (physical_dimension_pos hq))

theorem rawHitProbability_le_terminal (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    rawHitProbability hn hT x a N ≤ rawSpectrumMean hn hT x N 1 / a := by
  exact reference_hit_probability_le bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) ha N
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k)

section Regularity

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]

theorem measurable_rawSpectrumMean (hn : 0 < n) (hT : 0 < T) (t r : ℕ) :
    Measurable (fun x : RawSchedule n T q => rawSpectrumMean hn hT x t r) := by
  apply measurable_from_prod_countable_right
  intro σ
  exact measurable_referenceSpectrumMean
    (K := fun U : RawGates n T q => rawLayerInstrument.{0} hn hT σ U)
    (fun _ => bellOn) measurable_const
    (fun k h a => measurable_rawLayerInstrument hn hT σ k h a) t r

theorem measurable_rawHitProbability (hn : 0 < n) (hT : 0 < T) (a : ℝ) (N : ℕ) :
    Measurable (fun x : RawSchedule n T q => rawHitProbability hn hT x a N) := by
  apply measurable_from_prod_countable_right
  intro σ
  exact measurable_referenceHitProbability
    (C := fun _ : RawGates n T q => bellOn)
    (K := fun U => rawLayerInstrument.{0} hn hT σ U) measurable_const
    (fun k h a => measurable_rawLayerInstrument hn hT σ k h a) a N

theorem integrable_rawSpectrumMean (μ : Measure (RawSchedule n T q)) [IsProbabilityMeasure μ]
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q) (t r : ℕ) :
    Integrable (fun x => rawSpectrumMean hn hT x t r) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_rawSpectrumMean hn hT t r).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (rawSpectrumMean_nonneg hn hT x t r)]
  exact rawSpectrumMean_le_one hn hT hq x t r

theorem integrable_rawHitProbability (μ : Measure (RawSchedule n T q)) [IsProbabilityMeasure μ]
    (hn : 0 < n) (hT : 0 < T) (hq : 0 < q) (a : ℝ) (N : ℕ) :
    Integrable (fun x => rawHitProbability hn hT x a N) μ := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_rawHitProbability hn hT a N).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (rawHitProbability_nonneg hn hT x a N)]
  exact rawHitProbability_le_one hn hT hq x a N

end Regularity

section Averaging

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable [MeasurableSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (PhysicalBasis n q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {d : ℕ}

include ν in
/-- All-R spectrum of the actual original raw Born trajectory, with an
auxiliary dimension satisfying only its actual physical coordinate bound. -/
theorem original_raw_spectral_bound
    (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (hd : 0 < d) (hdq : d ≤ Fintype.card (PhysicalBasis n q))
    (P : Matrix (Fin d) (PhysicalBasis n q) ℂ) (hP : P * P.conjTranspose = 1) (r : ℕ) :
    (∫ x, rawSpectrumMean (by omega : 0 < n) (by omega : 0 < T) x T r
      ∂rawScheduleLaw μ p) ≤ (r : ℝ) / d +
      (Real.sqrt d * (Real.exp (Research.Constants.K q p * (T + 1) *
        Research.Constants.theta q p ^ (2 * n)) - 1)) / 2 := by
  letI := rawScheduleLaw_probability (n := n) (T := T) μ hp0 (by linarith : p ≤ 1)
  have hs := integrable_rawSpectrumMean (rawScheduleLaw μ p)
    (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) T r
  have he := integrable_rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T)
    P ν (rawScheduleLaw μ p) hd hP T
  have hp (x : RawSchedule n T q) : rawSpectrumMean (by omega : 0 < n) (by omega : 0 < T) x T r ≤
      (r : ℝ) / d + (∫ V, rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T) P V x T ∂ν) / 2 :=
    haar_bell_reference_transfer (A := RawLayerLabel q x.1)
      (S := fun _ => PhysicalBasis n q) ν
      (physical_dimension_pos (n := n) (q := q) (by omega : 0 < q)) hd P hP
      (rawLayerInstrument.{0} (by omega : 0 < n) (by omega : 0 < T) x.1 x.2) T r
      (fun k _ => rawLayerInstrument_complete (by omega) (by omega) x.1 x.2 k)
  calc
    _ ≤ ∫ x, ((r : ℝ) / d + (∫ V,
        rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T) P V x T ∂ν) / 2)
        ∂rawScheduleLaw μ p :=
      integral_mono hs ((integrable_const _).add (he.integral_prod_right.div_const 2)) hp
    _ = (r : ℝ) / d + (∫ z, rawMeanDeviation (by omega : 0 < n) (by omega : 0 < T)
        P z.1 z.2 T ∂ν.prod (rawScheduleLaw μ p)) / 2 := by
      rw [integral_add (integrable_const _) (he.integral_prod_right.div_const 2)]
      simp only [integral_const, measureReal_univ_eq_one, one_smul]
      rw [integral_div, ← integral_prod_symm _ he]
    _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_right
      (original_terminal_mean_bound μ ν hn hT hq hp0 hp1 hd hdq P hP) (by norm_num)) _

include ν in
/-- Actual original-mask, Haar-gate, and Born-record probability of any
physical largest-eigenvalue threshold crossing, with no time-union loss. -/
theorem original_raw_purification_bound
    (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (hd : 0 < d) (hdq : d ≤ Fintype.card (PhysicalBasis n q))
    (P : Matrix (Fin d) (PhysicalBasis n q) ℂ) (hP : P * P.conjTranspose = 1)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, rawHitProbability (by omega : 0 < n) (by omega : 0 < T) x a T
      ∂rawScheduleLaw μ p) ≤
      ((d : ℝ)⁻¹ + (Real.sqrt d * (Real.exp (Research.Constants.K q p * (T + 1) *
        Research.Constants.theta q p ^ (2 * n)) - 1)) / 2) / a := by
  letI := rawScheduleLaw_probability (n := n) (T := T) μ hp0 (by linarith : p ≤ 1)
  have hh := integrable_rawHitProbability (rawScheduleLaw μ p)
    (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) a T
  have hs := integrable_rawSpectrumMean (rawScheduleLaw μ p)
    (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) T 1
  have hm := integral_mono hh (hs.div_const a)
    (fun x => rawHitProbability_le_terminal (by omega : 0 < n) (by omega : 0 < T) x ha T)
  rw [integral_div] at hm
  apply hm.trans
  apply div_le_div_of_nonneg_right _ ha.le
  simpa only [Nat.cast_one, one_div] using original_raw_spectral_bound μ ν hn hT hq hp0 hp1 hd hdq P hP 1

end Averaging

section Manuscript

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

/-- The stated exponential-time slow-purification bound for the literal
raw circuit. The auxiliary Haar law and admissible compression projection
are both constructed inside the proof. -/
theorem literal_raw_slow_purification (hL : 128 ≤ 2 * n) (hT : 2 ≤ T)
    (hTH : T ≤ horizon (2 * n)) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    (∫ x, rawHitProbability (by omega : 0 < n) (by omega : 0 < T) x
      ((2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64)) T ∂rawScheduleLaw μ p) ≤
        purificationRate (2 * n) := by
  classical
  letI : MeasurableSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ) :=
    borel (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
  letI : BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ) := ⟨rfl⟩
  let ν := normalizedHaar (A := PhysicalBasis n q)
  have hd := horizon_pos (2 * n)
  have hdq : horizon (2 * n) ≤ Fintype.card (PhysicalBasis n q) := by
    simpa only [PhysicalBasis, Fintype.card_fun, Fintype.card_fin] using
      horizon_le_physical_dimension (2 * n) (by omega : 2 ≤ q)
  let P := coordinateCoisometry hdq
  have hP : P * P.conjTranspose = 1 := coordinateCoisometry_rows hdq
  have ha : 0 < (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64) := Real.rpow_pos_of_pos (by norm_num) _
  have hb := original_raw_purification_bound μ ν (by omega : 2 ≤ n) hT hq hp0 hp1 hd hdq P hP ha
  have he := temporal_horizon_bound (by exact_mod_cast hq : (256 : ℝ) ≤ q)
    hp0 hp1 hL (le_refl (horizon (2 * n))) hTH
  apply hb.trans
  calc
    _ ≤ ((horizon (2 * n) : ℝ)⁻¹ + epsilon (2 * n) / 2) /
        (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64) := by
      gcongr
    _ ≤ (3 * (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 32)) /
        (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64) :=
      div_le_div_of_nonneg_right (purification_terminal_rate hL) ha.le
    _ = _ := purification_threshold_rate (2 * n)

end Manuscript

end Research.QuantumRawPurification
