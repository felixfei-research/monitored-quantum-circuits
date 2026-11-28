import Research.QuantumRawContraction
import Research.QuantumRawLayerEvolution

/-!
# Exact original after-layer Born trajectory correspondence

The original literal layer evolution is identified with its graphOwner
wire path sum. This closes the final distinction between a named raw path
sum and the actual sequence of site-time projector measurements.
-/

namespace Research.QuantumRawBorn

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkRecords Research.QuantumVertexRegister
open Research.QuantumCylinderNetwork Research.QuantumGraphRecords
open Research.QuantumWireCoefficient Research.QuantumBrickworkChronology
open Research.QuantumWeightedChronology Research.QuantumRawFrontier
open Research.QuantumRawContraction Research.QuantumRawLayerEvolution
open Research.BrickworkPrefixSchedule

variable {n T q : ℕ}

theorem rawOpportunity_projectors (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (r : RawRecord q σ) (x : RealEdge (2 * n) T → Fin q) :
    (∏ o : Opportunity (2 * n) T,
      projectorCoeff (rawOpportunityLabels σ r o) (x (Research.BrickworkGraphMask.graphOwner hT o))) =
      rawProjectorFactor hT σ r x := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun o => σ o = true)]
  have hno : (∏ o : {o : Opportunity (2 * n) T // ¬ σ o = true},
      projectorCoeff (rawOpportunityLabels σ r o.val)
        (x (Research.BrickworkGraphMask.graphOwner hT o.val))) = 1 := by
    apply Finset.prod_eq_one
    intro o _
    simp only [rawOpportunityLabels, dif_neg o.property, projectorCoeff]
  rw [hno, mul_one]
  unfold rawProjectorFactor
  apply Finset.prod_congr rfl
  intro o _
  simp only [rawOpportunityLabels, dif_pos o.property, projectorCoeff]

/-- The product of all inserted full-system diagonal factors is exactly
the original site-time record projector product on the physical wires. -/
theorem rawGateWeight_frontier_product (hn : 2 ≤ n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (x : GateIndex n T → Pair q × Pair q) (z : Fin (2 * n) → Fin q) :
    (∏ j : Fin (Fintype.card (GateIndex n T)),
      rawGateWeight n T σ r j.val (reconstructed (by omega : 0 < n) hT x (j.val + 1) z)) =
      rawProjectorFactor hT σ r (arrivalValue z x) := by
  classical
  unfold rawGateWeight
  rw [Finset.prod_comm]
  have htprod (t : Fin T) :
      (∏ j : Fin (Fintype.card (GateIndex n T)),
        if gateCountBefore n T (t.val + 1) = j.val + 1 then
          rawLayerFactor σ r t (reconstructed (by omega : 0 < n) hT x (j.val + 1) z) else 1) =
      rawLayerFactor σ r t
        (reconstructed (by omega : 0 < n) hT x (gateCountBefore n T (t.val + 1)) z) := by
    have hp := gateCountBefore_pos hn t.val t.isLt
    have hc := gateCountBefore_le_card (n := n) (T := T) (t.val + 1)
    let j : Fin (Fintype.card (GateIndex n T)) :=
      ⟨gateCountBefore n T (t.val + 1) - 1, by omega⟩
    rw [Finset.prod_eq_single j]
    · have he : gateCountBefore n T (t.val + 1) = j.val + 1 := by dsimp [j]; omega
      rw [if_pos he, ← he]
    · intro k _ hkj
      apply if_neg
      intro he
      apply hkj
      apply Fin.ext
      dsimp [j]
      omega
    · simp
  simp_rw [htprod]
  simp only [rawLayerFactor]
  have hf (t : Fin T) (i : Fin (2 * n)) :
      reconstructed (by omega : 0 < n) hT x (gateCountBefore n T (t.val + 1)) z i =
        arrivalValue z x (Research.BrickworkGraphMask.graphOwner hT (t, i)) :=
    reconstructed_opportunity (by omega) hT x z (t, i)
  simp_rw [hf]
  calc
    _ = ∏ o : Opportunity (2 * n) T,
        projectorCoeff (rawOpportunityLabels σ r o)
          (arrivalValue z x (Research.BrickworkGraphMask.graphOwner hT o)) :=
      (Fintype.prod_prod_type (fun o : Opportunity (2 * n) T =>
        projectorCoeff (rawOpportunityLabels σ r o)
          (arrivalValue z x (Research.BrickworkGraphMask.graphOwner hT o)))).symm
    _ = _ := rawOpportunity_projectors hT σ r (arrivalValue z x)

/-- Independent weighted gate evolution equals the original raw record
wire path sum, with all original projector positions evaluated by the
proved physical frontier identity. -/
theorem weightedPhysicalAmplitude_eq_rawAmplitude (hn : 2 ≤ n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (a b : Fin (2 * n) → Fin q) :
    weightedPhysicalAmplitude (circuitBasis (by omega : 0 < n) hT)
        (circuitGates (by omega : 0 < n) hT U) (rawGateWeight n T σ r)
        (referenceCoefficient hT (fun _ => none)) (Fintype.card (GateIndex n T)) a b =
      rawAmplitude hT σ (wireCoefficient hT U) r a b := by
  rw [← weightedResourceAmplitude_unmeasured hq, weightedResourceAmplitude_graph,
    rawAmplitude_gate_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [rawGateWeight_frontier_product hn hT]

/-- The literal original circuit applies every actual gate in its physical
layer and then the original selected projectors on every site. Its full
trajectory amplitude equals the exact raw-record path sum; no Born-law or
raw/effective equivalence is supplied as a premise. -/
theorem literalLayerAmplitude_eq_rawAmplitude (hn : 2 ≤ n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (a b : Fin (2 * n) → Fin q) :
    literalLayerAmplitude (by omega : 0 < n) hT σ r U
        (referenceCoefficient hT (fun _ => none)) T a b =
      rawAmplitude hT σ (wireCoefficient hT U) r a b := by
  rw [literalLayerAmplitude_eq_weighted_prefix hn hT σ r U _ T le_rfl,
    gateCountBefore_horizon]
  exact weightedPhysicalAmplitude_eq_rawAmplitude hn hT hq σ r U a b

/-- Consistent original records give precisely the actual effective
projected-gate trajectory, with the same normalized input reference. -/
theorem literal_repeated_eq_effective_physical (hn : 2 ≤ n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT σ) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (a b : Fin (2 * n) → Fin q) :
    literalLayerAmplitude (by omega : 0 < n) hT σ (repeatRecord hT σ r) U
        (referenceCoefficient hT (fun _ => none)) T a b =
      physicalAmplitude (circuitBasis (by omega : 0 < n) hT) (circuitGates (by omega : 0 < n) hT U)
        (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r))
        (referenceCoefficient hT (fun _ => none)) (Fintype.card (GateIndex n T)) a b := by
  rw [literalLayerAmplitude_eq_rawAmplitude hn hT hq]
  exact repeated_rawAmplitude_eq_physicalAmplitude (by omega) hT hq σ r U a b

/-- Every inconsistent original record is a zero literal physical branch,
before probability normalization or averaging. -/
theorem literal_inconsistent_zero (hn : 2 ≤ n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (hr : ¬ Consistent hT σ r) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (a b : Fin (2 * n) → Fin q) :
    literalLayerAmplitude (by omega : 0 < n) hT σ r U
        (referenceCoefficient hT (fun _ => none)) T a b = 0 := by
  rw [literalLayerAmplitude_eq_rawAmplitude hn hT hq]
  exact congrArg (fun C => C a b)
    (inconsistent_amplitude_zero hT σ (wireCoefficient hT U) r hr)

end Research.QuantumRawBorn
