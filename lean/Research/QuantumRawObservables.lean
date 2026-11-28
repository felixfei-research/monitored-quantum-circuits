import Research.QuantumRawHistory

/-!
# Actual raw instrument Born averages and exact effective-record reduction

Every inconsistent original branch is retained and proved zero. The
consistent-record bijection then gives equality of arbitrary observables
vanishing at the zero amplitude, for any input/reference matrix.
-/

namespace Research.QuantumRawObservables

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumBrickworkChronology
open Research.QuantumRawLayerEvolution Research.QuantumRawInstrument
open Research.QuantumRawHistory Research.InstrumentTree Research.BornConservation
open Research.QuantumTracePrefix Research.QuantumCutCore

variable {n T q : ℕ} {R V : Type*}

theorem literal_record_sum_exact [AddCommMonoid V]
    (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : Matrix R (Fin (2 * n) → Fin q) ℂ)
    (F : Matrix R (Fin (2 * n) → Fin q) ℂ → V) (hF : F 0 = 0) :
    (∑ r : RawRecord q σ,
      F (literalLayerAmplitude (by omega : 0 < n) hT σ r U ψ T)) =
      ∑ r : EffectiveRecord q hT σ,
        F (physicalAmplitude (circuitBasis (by omega : 0 < n) hT)
          (circuitGates (by omega : 0 < n) hT U)
          (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r)) ψ
          (Fintype.card (GateIndex n T))) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (Consistent hT σ)
    (fun r => F (literalLayerAmplitude (by omega : 0 < n) hT σ r U ψ T))]
  have hz : (∑ r : {r : RawRecord q σ // ¬ Consistent hT σ r},
      F (literalLayerAmplitude (by omega : 0 < n) hT σ r.val U ψ T)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    rw [literal_inconsistent_any_input hn hT hq σ r.val r.property U ψ, hF]
  rw [hz, add_zero]
  apply Fintype.sum_equiv (consistentRecordEquiv hT σ)
  intro r
  congr 1
  have hr : repeatRecord hT σ (consistentRecordEquiv hT σ r) = r.val :=
    congrArg Subtype.val ((consistentRecordEquiv hT σ).left_inv r)
  rw [← hr, literal_repeated_any_input hn hT hq]

theorem history_record_sum_exact [AddCommMonoid V]
    (hn : 0 < n) (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : Matrix R (Fin (2 * n) → Fin q) ℂ)
    (F : Matrix R (Fin (2 * n) → Fin q) ℂ → V) :
    (∑ h : History (RawLayerLabel q σ) T,
      F (amplitude ψ (rawLayerInstrument hn hT σ U) T h)) =
      ∑ r : RawRecord q σ, F (literalLayerAmplitude hn hT σ r U ψ T) := by
  apply Fintype.sum_equiv (rawHistoryRecordEquiv σ)
  intro h
  rw [amplitude_rawHistoryRecord]

/-- The complete true raw instrument average reduces exactly to the
chronological effective-record average for any observable vanishing at 0. -/
theorem history_effective_sum_exact [AddCommMonoid V]
    (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : Matrix R (Fin (2 * n) → Fin q) ℂ)
    (F : Matrix R (Fin (2 * n) → Fin q) ℂ → V) (hF : F 0 = 0) :
    (∑ h : History (RawLayerLabel q σ) T,
      F (amplitude ψ (rawLayerInstrument (by omega : 0 < n) hT σ U) T h)) =
      ∑ r : EffectiveRecord q hT σ,
        F (physicalAmplitude (circuitBasis (by omega : 0 < n) hT)
          (circuitGates (by omega : 0 < n) hT U)
          (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r)) ψ
          (Fintype.card (GateIndex n T))) := by
  rw [history_record_sum_exact]
  exact literal_record_sum_exact hn hT hq σ U ψ F hF

/-- Genuine Schatten-one terminal reference error of the original raw
instrument, including all original histories and their exact Born weights. -/
theorem meanTraceDeviation_effective [Fintype R] [DecidableEq R]
    (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : Matrix R (Fin (2 * n) → Fin q) ℂ) (c : Mat R) :
    meanTraceDeviation ψ (rawLayerInstrument (by omega : 0 < n) hT σ U) c T =
      ∑ r : EffectiveRecord q hT σ,
        bornWeight (physicalAmplitude (circuitBasis (by omega : 0 < n) hT)
          (circuitGates (by omega : 0 < n) hT U)
          (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r)) ψ
          (Fintype.card (GateIndex n T))) *
        traceNorm (normalizedReference
          (physicalAmplitude (circuitBasis (by omega : 0 < n) hT)
            (circuitGates (by omega : 0 < n) hT U)
            (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r)) ψ
            (Fintype.card (GateIndex n T))) - c) := by
  exact history_effective_sum_exact hn hT hq σ U ψ
    (fun C => bornWeight C * traceNorm (normalizedReference C - c)) (by simp [bornWeight])

end Research.QuantumRawObservables
