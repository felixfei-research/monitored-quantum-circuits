import Research.QuantumTemporalEncoderAverage
import Research.QuantumCoordinateCoisometry
import Research.QuantumUnitaryHaar
import Research.QuantumMemoryRates

/-!
# A fixed encoder with exponential lifetime for the original raw circuit

The encoder and the local gates use constructed normalized Haar measures.
The physical schedule uses the original independent site-time Bernoulli
mask, and the literal complete after-layer instrument. The final endpoint
has no supplied coisometry, terminal error budget, norm conversion, or
measurability premise.
-/

namespace Research.QuantumTemporalSelection

open scoped BigOperators Matrix
open MeasureTheory
open Research.HaarChoiCore Research.QuantumCutCore
open Research.QuantumEncoderSelection Research.QuantumEncoderLaw
open Research.QuantumRawInstrument Research.QuantumRawMeasure
open Research.QuantumCoordinateCoisometry Research.QuantumUnitaryHaar
open Research.QuantumMemoryRates Research.QuantumRecoveryTree

local instance gateMeasurableSpace (q : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ) := borel _

local instance gateBorelSpace (q : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Pair q) ℂ) := ⟨rfl⟩

local instance physicalMeasurableSpace (n q : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ) := borel _

local instance physicalBorelSpace (n q : ℕ) :
    BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ) := ⟨rfl⟩

local instance maskMeasurableSpace (n T : ℕ) : MeasurableSpace (RawMask n T) := ⊤

local instance maskMeasurableSingletonClass (n T : ℕ) :
    MeasurableSingletonClass (RawMask n T) := ⟨fun _ => trivial⟩

/-- The actual original mask and local Haar gate law. -/
noncomputable def circuitLaw (n T q : ℕ) (p : ℝ) : Measure (RawSchedule n T q) :=
  rawScheduleLaw (normalizedHaar (A := Pair q)) p

noncomputable def recoveredInfidelity {n T q d : ℕ} (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (PhysicalBasis n q) (Fin d) ℂ) (i₀ : Fin d)
    (x : RawSchedule n T q) (t : ℕ) : ℝ :=
  decodedTreeInfidelity E (rawLayerInstrument.{0} hn hT x.1 x.2) i₀ t

noncomputable def recoveredHalfDiamond {n T q d : ℕ} (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (PhysicalBasis n q) (Fin d) ℂ) (i₀ : Fin d)
    (x : RawSchedule n T q) (t : ℕ) : ℝ :=
  treeDiamondError E (rawLayerInstrument.{0} hn hT x.1 x.2) i₀ t

/-- The same encoder, selected before the original random mask and gates,
controls the expected maximum of both actual recovery errors through the
entire exponential lifetime. Both maxima occur inside the expectation. -/
theorem exists_memory_encoder {n q d : ℕ} {p : ℝ}
    (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (hL : 128 ≤ 2 * n) (hd : 0 < d) (hdH : d ≤ horizon (2 * n)) :
    ∃ E : Matrix (PhysicalBasis n q) (Fin d) ℂ,
      E.conjTranspose * E = 1 ∧
      Integrable (fun x => Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredInfidelity (by omega : 0 < n) (horizon_pos (2 * n)) E ⟨0, hd⟩ x))
        (circuitLaw n (horizon (2 * n)) q p) ∧
      (∫ x, Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredInfidelity (by omega : 0 < n) (horizon_pos (2 * n)) E ⟨0, hd⟩ x)
        ∂circuitLaw n (horizon (2 * n)) q p) ≤ epsilon (2 * n) ∧
      Integrable (fun x => Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredHalfDiamond (by omega : 0 < n) (horizon_pos (2 * n)) E ⟨0, hd⟩ x))
        (circuitLaw n (horizon (2 * n)) q p) ∧
      (∫ x, Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredHalfDiamond (by omega : 0 < n) (horizon_pos (2 * n)) E ⟨0, hd⟩ x)
        ∂circuitLaw n (horizon (2 * n)) q p) ≤ diamondRate (2 * n) := by
  have hn : 2 ≤ n := by omega
  have hT : 2 ≤ horizon (2 * n) := (by norm_num : 2 ≤ 16).trans (horizon_ge_sixteen hL)
  have hdq : d ≤ Fintype.card (PhysicalBasis n q) := by
    simpa only [PhysicalBasis, Fintype.card_fun, Fintype.card_fin] using
      hdH.trans (horizon_le_physical_dimension (2 * n) (by omega : 2 ≤ q))
  let P : Matrix (Fin d) (PhysicalBasis n q) ℂ := coordinateCoisometry hdq
  have hP : P * P.conjTranspose = 1 := coordinateCoisometry_rows hdq
  let μ : Measure (Matrix.unitaryGroup (Pair q) ℂ) := normalizedHaar
  let ν : Measure (Matrix.unitaryGroup (PhysicalBasis n q) ℂ) := normalizedHaar
  letI : IsProbabilityMeasure μ := normalizedHaar_isProbability
  letI : μ.IsMulLeftInvariant := normalizedHaar_leftInvariant
  letI : IsProbabilityMeasure ν := normalizedHaar_isProbability
  letI : ν.IsMulLeftInvariant := normalizedHaar_leftInvariant
  letI : IsProbabilityMeasure (rawScheduleLaw (n := n) (T := horizon (2 * n)) μ p) :=
    rawScheduleLaw_probability μ hp0 (by linarith)
  have hb := Research.QuantumTemporalEncoderAverage.original_terminal_mean_bound
    μ ν hn hT hq hp0 hp1 hd hdq P hP
  have hbudget : (∫ z : Matrix.unitaryGroup (PhysicalBasis n q) ℂ ×
      RawSchedule n (horizon (2 * n)) q,
      rawMeanDeviation (by omega : 0 < n) (horizon_pos (2 * n)) P z.1 z.2
        (horizon (2 * n)) ∂ν.prod (rawScheduleLaw μ p)) ≤ epsilon (2 * n) :=
    hb.trans (temporal_horizon_bound (by exact_mod_cast hq) hp0 hp1 hL hdH le_rfl)
  obtain ⟨V, hE, _, _, hI, hIb, hD, hDb⟩ :=
    exists_raw_encoder_all_prefixes (by omega : 0 < n) (horizon_pos (2 * n))
      P ν (rawScheduleLaw μ p) hd hP ⟨0, hd⟩ (epsilon (2 * n)) hbudget
  refine ⟨haarEncoder P V, hE, hI, hIb, hD, ?_⟩
  exact hDb.trans (dimension_times_epsilon (2 * n) hdH)

/-- The full advertised number floor(L/32) of logical qubits is retained
for 2^floor(L/32) complete physical layers with the same fixed encoder. -/
theorem exists_full_rate_memory_encoder {n q : ℕ} {p : ℝ}
    (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (hL : 128 ≤ 2 * n) :
    ∃ E : Matrix (PhysicalBasis n q) (Fin (horizon (2 * n))) ℂ,
      E.conjTranspose * E = 1 ∧
      Integrable (fun x => Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredInfidelity (by omega : 0 < n) (horizon_pos (2 * n)) E
          ⟨0, horizon_pos (2 * n)⟩ x)) (circuitLaw n (horizon (2 * n)) q p) ∧
      (∫ x, Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredInfidelity (by omega : 0 < n) (horizon_pos (2 * n)) E
          ⟨0, horizon_pos (2 * n)⟩ x) ∂circuitLaw n (horizon (2 * n)) q p) ≤ epsilon (2 * n) ∧
      Integrable (fun x => Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredHalfDiamond (by omega : 0 < n) (horizon_pos (2 * n)) E
          ⟨0, horizon_pos (2 * n)⟩ x)) (circuitLaw n (horizon (2 * n)) q p) ∧
      (∫ x, Research.ScheduleSelection.prefixMax (horizon (2 * n))
        (recoveredHalfDiamond (by omega : 0 < n) (horizon_pos (2 * n)) E
          ⟨0, horizon_pos (2 * n)⟩ x) ∂circuitLaw n (horizon (2 * n)) q p) ≤ diamondRate (2 * n) :=
  exists_memory_encoder hq hp0 hp1 hL (horizon_pos (2 * n)) le_rfl

end Research.QuantumTemporalSelection
