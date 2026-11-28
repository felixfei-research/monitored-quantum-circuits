import Research.QuantumGraphReassociation
import Research.QuantumChronological

/-!
# Actual wire-indexed form of the brick-wall resource coefficient

The graph coefficient is reindexed by the proved departure/arrival wire
inventory, preserving every endpoint and every normalized edge factor.
-/

namespace Research.QuantumWireCoefficient

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.QuantumVertexRegister
open Research.QuantumGraphResource Research.QuantumCylinderNetwork
open Research.QuantumGraphReassociation

def pairPort {q : ℕ} (a : Pair q) (b : Bool) : Fin q := if b then a.2 else a.1

def departureValue {n T q : ℕ} (r : Fin (2 * n) → Fin q)
    (x : GateIndex n T → Pair q × Pair q) : DepartureEdge (2 * n) T → Fin q
  | .inl i => r i
  | .inr w => pairPort (x (gateOfWire w)).1 (sideOfWire w)

def arrivalValue {n T q : ℕ} (z : Fin (2 * n) → Fin q)
    (x : GateIndex n T → Pair q × Pair q) : ArrivalEdge (2 * n) T → Fin q
  | .inl w => pairPort (x (gateOfWire w)).2 (sideOfWire w)
  | .inr i => z i

theorem fullVertex_departure {n T q : ℕ} (hT : 0 < T)
    (r z : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (e : RealEdge (2 * n) T) :
    (fullVertexConfigurationEquiv hT).symm ((r, z), x) (e, false) =
      departureValue r x (wireInventoryEquiv hT e) := by
  rw [fullVertex_configuration]
  cases he : wireInventoryEquiv hT e with
  | inl i =>
    simp [endpointSlotEquiv, endpointInventoryEquiv, inventoryRegroup,
      vertexAssignment, departureValue, he]
  | inr w =>
    simp [endpointSlotEquiv, endpointInventoryEquiv, inventoryRegroup,
      vertexAssignment, departureValue, he, wireGateEquiv, fourPortEquiv, pairPort]

theorem fullVertex_arrival {n T q : ℕ} (hT : 0 < T)
    (r z : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (e : RealEdge (2 * n) T) :
    (fullVertexConfigurationEquiv hT).symm ((r, z), x) (e, true) =
      arrivalValue z x e := by
  rw [fullVertex_configuration]
  cases e with
  | inl w =>
    simp [endpointSlotEquiv, endpointInventoryEquiv, inventoryRegroup,
      vertexAssignment, arrivalValue, wireGateEquiv, fourPortEquiv, pairPort]
  | inr i => rfl

/-- The original resource coefficient is exactly the normalized edge
product on the physical departure inventory. No wire graph is substituted
by a graph of equal cardinality. -/
theorem graphCoefficient_departure {n T q : ℕ} (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r z : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT labels r z x =
      ∏ d : DepartureEdge (2 * n) T,
        edgeCoeff (labels (toArrival hT d))
          (departureValue r x d) (arrivalValue z x (toArrival hT d)) := by
  unfold graphCoefficient productEdgeAmplitude
  rw [← (wireInventoryEquiv hT).symm.prod_comp]
  apply Finset.prod_congr rfl
  intro d _
  rw [fullVertex_departure, fullVertex_arrival]
  simp only [Equiv.apply_symm_apply]
  rfl

noncomputable def referenceCoefficient {n T q : ℕ} (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r z : Fin (2 * n) → Fin q) : ℂ :=
  ∏ i : Fin (2 * n), edgeCoeff (labels (toArrival hT (.inl i))) (r i) (z i)

def outgoingLabels {n T q : ℕ} (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q)) (g : GateIndex n T) : Labels q :=
  (labels (toArrival hT (.inr (wireOfGate g false))),
    labels (toArrival hT (.inr (wireOfGate g true))))

/-- The same physical coefficient separated into its input reference
factors and exactly two outgoing normalized edge factors per gate. -/
theorem graphCoefficient_gate_product {n T q : ℕ} (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r z : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT labels r z x =
      referenceCoefficient hT labels r
        (fun i => arrivalValue z x (toArrival hT (.inl i))) *
      ∏ g : GateIndex n T,
        edgeCoeff (outgoingLabels hT labels g).1 (x g).1.1
          (arrivalValue z x (toArrival hT (.inr (wireOfGate g false)))) *
        edgeCoeff (outgoingLabels hT labels g).2 (x g).1.2
          (arrivalValue z x (toArrival hT (.inr (wireOfGate g true)))) := by
  rw [graphCoefficient_departure, Fintype.prod_sum_type]
  change referenceCoefficient hT labels r
      (fun i => arrivalValue z x (toArrival hT (.inl i))) * _ = _
  congr 1
  rw [← (wireGateEquiv n T).symm.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro g _
  simp only [Fintype.prod_bool]
  simp only [wireGateEquiv, Equiv.coe_fn_symm_mk, departureValue,
    gateOfWire_wireOfGate, sideOfWire_wireOfGate, pairPort, Bool.false_eq_true,
    if_false, if_true, outgoingLabels]
  exact mul_comm _ _

/-- The actual next active time is the first possible later active gate
on the same site, including the one-step idle boundary interval. -/
theorem nextTime_le_of_active_after {L t u i : ℕ}
    (htu : t < u) (hu : active L u i) : nextTime L t i ≤ u := by
  unfold nextTime
  split_ifs with h
  · omega
  · have hne : u ≠ t + 1 := by
      intro he
      exact h (he ▸ hu)
    omega

end Research.QuantumWireCoefficient
