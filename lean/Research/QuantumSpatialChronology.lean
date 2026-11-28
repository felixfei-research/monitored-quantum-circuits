import Research.QuantumSpatialReassociation
import Research.QuantumBrickworkChronology

/-!
# The product-input spatial graph is the chronological physical circuit

The output half and complementary indices are split explicitly. The actual
reference-stub factors are the prescribed pure input vectors, and every
remaining wire is the same outgoing edge used by the proved chronological
brick-wall schedule.
-/

namespace Research.QuantumSpatialChronology

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.QuantumVertexRegister
open Research.QuantumCylinderNetwork Research.QuantumWireCoefficient
open Research.QuantumChronological Research.BrickworkSchedule Research.QuantumBrickworkChronology
open Research.QuantumSpatialResource Research.QuantumSpatialCoordinates

variable {n T q : ℕ}

def outputJoin (a b : Fin n → Fin q) (i : Fin (2 * n)) : Fin q :=
  if h : i.val < n then a ⟨i.val, h⟩ else b ⟨i.val - n, by have := i.isLt; omega⟩

def outputCut : (Fin (2 * n) → Fin q) ≃ (Fin n → Fin q) × (Fin n → Fin q) where
  toFun z := (fun i => z ⟨i.val, by have := i.isLt; omega⟩,
    fun i => z ⟨n + i.val, by have := i.isLt; omega⟩)
  invFun p := outputJoin p.1 p.2
  left_inv z := by
    funext i
    dsimp only [outputJoin]
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [outputJoin, i.isLt]
    · funext i
      simp [outputJoin]

def traceBoundaryEquiv : (TraceBoundary n → Fin q) ≃
    (Fin (2 * n) → Fin q) × (Fin n → Fin q) := Equiv.sumArrowEquivProdArrow _ _ _

theorem vertexConfiguration_full (hT : 0 < T) (r : Fin n → Fin q)
    (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (z : RealEdge (2 * n) T × Bool) :
    vertexConfiguration hT r b x z =
      (fullVertexConfigurationEquiv hT).symm
        (((fun i => b (.inl i)), outputJoin r (fun i => b (.inr i))), x) z := by
  rw [Research.QuantumGraphReassociation.fullVertex_configuration]
  change vertexAssignment r b x (endpointSlotEquiv hT z) =
    Research.QuantumGraphReassociation.vertexAssignment
      (fun i => b (.inl i)) (outputJoin r (fun i => b (.inr i))) x (endpointSlotEquiv hT z)
  cases endpointSlotEquiv hT z with
  | inl a => cases a <;> rfl
  | inr a => rfl

noncomputable def initialAmplitude (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (a z : Fin (2 * n) → Fin q) : ℂ :=
  ∏ i, initialCoefficient hq α i (a i) (z i)

theorem initialAmplitude_mass (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1) :
    amplitudeWeight (initialAmplitude hq α) = 1 := by
  change Research.QuantumCutCore.hsSq (Research.QuantumCutCore.edgeTensor
    (initialCoefficient hq α)) = 1
  rw [Research.QuantumCutCore.edgeTensor_hsSq]
  simp_rw [initialCoefficient_mass hq α hα]
  simp

theorem outgoing_is_spatial (hT : 0 < T) (w : Wire (2 * n) T) :
    spatialEdge (toArrival hT (.inr w)) := by
  apply (spatialEdge_iff_departure hT _).mpr
  exact ⟨w, (wireInventoryEquiv hT).apply_symm_apply (.inr w)⟩

/-- The complete original coefficient factors into exactly its pure input
and the two actual outgoing edges of every valid gate. -/
theorem graphCoefficient_gate_product (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q)
    (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT hq α labels r b x =
      initialAmplitude hq α (fun i => b (.inl i))
        (fun i => arrivalValue (outputJoin r (fun i => b (.inr i))) x (toArrival hT (.inl i))) *
      ∏ g : GateIndex n T,
        edgeCoeff (outgoingLabels hT labels g).1 (x g).1.1
          (arrivalValue (outputJoin r (fun i => b (.inr i))) x
            (toArrival hT (.inr (wireOfGate g false)))) *
        edgeCoeff (outgoingLabels hT labels g).2 (x g).1.2
          (arrivalValue (outputJoin r (fun i => b (.inr i))) x
            (toArrival hT (.inr (wireOfGate g true)))) := by
  classical
  unfold Research.QuantumSpatialCoordinates.graphCoefficient productAmplitude
  simp_rw [vertexConfiguration_full, fullVertex_departure, fullVertex_arrival]
  rw [← (wireInventoryEquiv hT).symm.prod_comp, Fintype.prod_sum_type]
  simp only [Equiv.apply_symm_apply]
  have hi : (∏ i : Fin (2 * n), spatialEdgeCoefficient hq α labels (toArrival hT (.inl i))
      (departureValue (fun i => b (.inl i)) x (.inl i))
      (arrivalValue (outputJoin r (fun i => b (.inr i))) x (toArrival hT (.inl i)))) =
      initialAmplitude hq α (fun i => b (.inl i))
        (fun i => arrivalValue (outputJoin r (fun i => b (.inr i))) x (toArrival hT (.inl i))) := by
    apply Finset.prod_congr rfl
    intro i _
    exact spatialEdgeCoefficient_reference hT hq α labels i _ _
  change (∏ i : Fin (2 * n), spatialEdgeCoefficient hq α labels (toArrival hT (.inl i))
      (departureValue (fun i => b (.inl i)) x (.inl i))
      (arrivalValue (outputJoin r (fun i => b (.inr i))) x (toArrival hT (.inl i)))) * _ = _
  rw [hi]
  congr 1
  change (∏ w : Wire (2 * n) T, spatialEdgeCoefficient hq α labels (toArrival hT (.inr w))
    (departureValue (fun i => b (.inl i)) x (.inr w))
    (arrivalValue (outputJoin r (fun i => b (.inr i))) x (toArrival hT (.inr w)))) = _
  simp_rw [spatialEdgeCoefficient, outgoing_is_spatial, if_true]
  rw [← (wireGateEquiv n T).symm.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro g _
  simp only [Fintype.prod_bool]
  simp only [wireGateEquiv, Equiv.coe_fn_symm_mk, departureValue,
    gateOfWire_wireOfGate, sideOfWire_wireOfGate, pairPort, Bool.false_eq_true,
    if_false, if_true, outgoingLabels]
  exact mul_comm _ _

theorem graphCoefficient_eq_sequentialCoefficient (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q)
    (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT hq α labels r b x =
      sequentialCoefficient (circuitBasis hn hT) (circuitLabels hn hT labels)
        (initialAmplitude hq α) (Fintype.card (GateIndex n T)) (fun i => b (.inl i))
        (outputJoin r (fun i => b (.inr i))) (fun j => x (schedule n T j)) := by
  let z := outputJoin r (fun i => b (.inr i))
  have hf := sequentialCoefficient_frontiers (circuitBasis hn hT)
    (circuitLabels hn hT labels) (initialAmplitude hq α)
    (fun j => x (gateAt hn hT j)) (Fintype.card (GateIndex n T)) (fun i => b (.inl i)) z
  simp only [gateAt_fin] at hf
  rw [hf]
  change graphCoefficient hT hq α labels r b x =
    initialAmplitude hq α (fun i => b (.inl i)) (reconstructed hn hT x 0 z) *
      ∏ j : Fin (Fintype.card (GateIndex n T)),
        edgeCoeff (circuitLabels hn hT labels j.val).1 (x (schedule n T j)).1.1
          (circuitBasis hn hT j.val (reconstructed hn hT x (j.val + 1) z)).1.1 *
        edgeCoeff (circuitLabels hn hT labels j.val).2 (x (schedule n T j)).1.2
          (circuitBasis hn hT j.val (reconstructed hn hT x (j.val + 1) z)).1.2
  have hinput : reconstructed hn hT x 0 z =
      fun i => arrivalValue z x (toArrival hT (.inl i)) := by
    funext i
    exact reconstructed_initial hn hT x z i
  rw [hinput, graphCoefficient_gate_product]
  congr 1
  simp only [reconstructed_pair, circuitLabels, gateAt_fin]
  exact ((schedule n T).prod_comp _).symm

/-- Exact identification with the actual chronological resource amplitude,
including the product initial state and left/right physical output split. -/
theorem physicalCoefficient_eq_resourceAmplitude (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) :
    physicalCoefficient (graphCoefficient hT hq α labels) U r b =
      resourceAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (circuitLabels hn hT labels) (initialAmplitude hq α) (Fintype.card (GateIndex n T))
        (fun i => b (.inl i)) (outputJoin r (fun i => b (.inr i))) := by
  classical
  rw [resourceAmplitude_eq_coefficient_sum]
  unfold physicalCoefficient
  let e : (Fin (Fintype.card (GateIndex n T)) → Pair q × Pair q) ≃
      (GateIndex n T → Pair q × Pair q) :=
    Equiv.arrowCongr (schedule n T) (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [graphCoefficient_eq_sequentialCoefficient hn hT]
  have he (j : Fin (Fintype.card (GateIndex n T))) : e x (schedule n T j) = x j := by simp [e]
  simp only [he]
  congr 1
  rw [← (schedule n T).prod_comp]
  apply Finset.prod_congr rfl
  intro j _
  simp only [he, circuitGates, gateAt_fin]

/-- The spatial graph's normalization is exactly the derived homogeneous
Born amplitude factor, for the actual product-input circuit. -/
theorem physicalCoefficient_eq_physicalAmplitude (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) :
    physicalCoefficient (graphCoefficient hT hq α labels) U r b =
      rootDim q ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) *
        physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
          (circuitLabels hn hT labels) (initialAmplitude hq α) (Fintype.card (GateIndex n T))
          (fun i => b (.inl i)) (outputJoin r (fun i => b (.inr i))) := by
  rw [physicalCoefficient_eq_resourceAmplitude hn hT, resourceAmplitude_eq hq]

end Research.QuantumSpatialChronology
