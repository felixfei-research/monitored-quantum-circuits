import Research.QuantumGraphMultinorm
import Research.QuantumCylinderNetwork
import Research.QuantumContractionOrder
import Research.QuantumPartitionContraction

/-!
# Canonical coordinate identities for the actual graph contraction

This file joins vertex-ordered coefficients with selected-edge coordinates.
All basis changes below are explicit bijections of the physical endpoints.
-/

namespace Research.QuantumGraphReassociation

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTensorization
open Research.QuantumGraphResource Research.QuantumVertexRegister
open Research.QuantumCylinderNetwork Research.QuantumContractionOrder
open Research.BrickworkGeometry

section EndpointEvaluation

variable {E : Type} [Fintype E] [DecidableEq E] {q : ℕ}
variable (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R]

omit [Fintype E] [DecidableEq E] in
theorem assembled_retained
    (hS : ∀ e, S e → R (e, false) ∧ ¬ R (e, true))
    (x : (Selected S → Fin q) × (Retained S R → Fin q))
    (y : (Selected S → Fin q) × (Traced S R → Fin q))
    (z : E × Bool) (hr : R z) :
    (endpointEquiv S R).symm (x, y) z = retainedEquiv S R hS x ⟨z, hr⟩ := by
  rcases z with ⟨e, b⟩
  by_cases hs : S e
  · cases b
    · simp [endpointEquiv, assemble, retainedEquiv, hs]
    · exact False.elim ((hS e hs).2 hr)
  · simp [endpointEquiv, assemble, retainedEquiv, hs, restAssignment, hr]

omit [Fintype E] [DecidableEq E] in
theorem assembled_traced
    (hS : ∀ e, S e → R (e, false) ∧ ¬ R (e, true))
    (x : (Selected S → Fin q) × (Retained S R → Fin q))
    (y : (Selected S → Fin q) × (Traced S R → Fin q))
    (z : E × Bool) (hr : ¬ R z) :
    (endpointEquiv S R).symm (x, y) z = tracedEquiv S R hS y ⟨z, hr⟩ := by
  rcases z with ⟨e, b⟩
  by_cases hs : S e
  · cases b
    · exact False.elim (hr (hS e hs).1)
    · simp [endpointEquiv, assemble, tracedEquiv, hs]
  · simp [endpointEquiv, assemble, tracedEquiv, hs, restAssignment, hr]

end EndpointEvaluation

def vertexAssignment {n T q : ℕ} (r b : Fin (2 * n) → Fin q)
    (x : GateIndex n T → Pair q × Pair q) : PortSlot n T → Fin q
  | .inl (.inl i) => r i
  | .inl (.inr i) => b i
  | .inr (g, p) => (fourPortEquiv q).symm (x g) p

theorem fullVertex_configuration {n T q : ℕ} (hT : 0 < T)
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (z : RealEdge (2 * n) T × Bool) :
    (fullVertexConfigurationEquiv hT).symm ((r, b), x) z =
      vertexAssignment r b x (endpointSlotEquiv hT z) := by
  rcases hs : endpointSlotEquiv hT z with (i | i) | ⟨g, p⟩ <;>
    simp [fullVertexConfigurationEquiv, vertexAssignment, hs]

def markedGateConfigurationEquiv {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool) :
    (({g : GateIndex n T // M g} → Pair q × Pair q) × (Fin (2 * n) → Fin q)) ≃
      ({z : RealEdge (2 * n) T × Bool // retainedEndpoint hT M o z} → Fin q) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q)))).symm.trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
          (Equiv.arrowCongr
            ((retainedEndpointSlotEquiv hT M o).trans (retainedSlotEquiv M)).symm
              (Equiv.refl _))))

theorem markedRegister_configuration {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) [DecidablePred M] (o : RealEdge (2 * n) T → Bool)
    (m : {g : GateIndex n T // M g} → Pair q × Pair q) (r : Fin (2 * n) → Fin q) :
    markedRegisterEquiv hT M o
      ((registerGateEquiv (Pair q × Pair q) (Fin (2 * n) → Fin q) {g // M g}).symm (m, r)) =
      markedGateConfigurationEquiv hT M o (m, r) := by
  simp only [markedRegisterEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem retainedSlot_lookup {n T q : ℕ} (M : GateIndex n T → Prop)
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (s : {s : PortSlot n T // retainedSlot M s}) :
    (match retainedSlotEquiv M s with
      | .inl i => r i
      | .inr (g, p) => (fourPortEquiv q).symm (x g.val) p) =
      vertexAssignment r b x s.val := by
  rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
  · rfl
  · exact h.elim
  · rfl

theorem markedGateConfiguration_restrict {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool)
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (z : {z : RealEdge (2 * n) T × Bool // retainedEndpoint hT M o z}) :
    markedGateConfigurationEquiv hT M o ((fun g => x g.val), r) z =
      vertexAssignment r b x (orientedEndpointSlotEquiv hT o z.val) := by
  have h := retainedSlot_lookup M r b x (retainedEndpointSlotEquiv hT M o z)
  cases hs : retainedSlotEquiv M (retainedEndpointSlotEquiv hT M o z) with
  | inl i => simpa [markedGateConfigurationEquiv, hs] using h
  | inr p =>
    rcases p with ⟨g, p⟩
    simpa [markedGateConfigurationEquiv, hs] using h

def tracedSlotEquiv {n T : ℕ} (N : GateIndex n T → Prop) :
    {s : PortSlot n T // ¬ retainedSlot N s} ≃
      Fin (2 * n) ⊕ ({g : GateIndex n T // ¬ N g} × (Bool × Bool)) where
  toFun s := match s with
    | ⟨.inl (.inl _), h⟩ => False.elim (h trivial)
    | ⟨.inl (.inr i), _⟩ => .inl i
    | ⟨.inr (g, p), h⟩ => .inr (⟨g, h⟩, p)
  invFun s := match s with
    | .inl i => ⟨.inl (.inr i), not_false⟩
    | .inr (g, p) => ⟨.inr (g.val, p), g.property⟩
  left_inv s := by
    rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
    · exact (h trivial).elim
    · rfl
    · rfl
  right_inv s := by
    rcases s with i | ⟨g, p⟩ <;> rfl

def tracedEndpointSlotEquiv {n T : ℕ} (hT : 0 < T) (N : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool) :
    {z : RealEdge (2 * n) T × Bool // ¬ retainedEndpoint hT N o z} ≃
      {s : PortSlot n T // ¬ retainedSlot N s} :=
  (orientedEndpointSlotEquiv hT o).subtypeEquiv (fun _ => Iff.rfl)

/-- The traced boundary is the physical output boundary. -/
def tracedGateConfigurationEquiv {n T q : ℕ} (hT : 0 < T)
    (N : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool) :
    (({g : GateIndex n T // ¬ N g} → Pair q × Pair q) × (Fin (2 * n) → Fin q)) ≃
      ({z : RealEdge (2 * n) T × Bool // ¬ retainedEndpoint hT N o z} → Fin q) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q)))).symm.trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
          (Equiv.arrowCongr
            ((tracedEndpointSlotEquiv hT N o).trans (tracedSlotEquiv N)).symm
              (Equiv.refl _))))

theorem tracedSlot_lookup {n T q : ℕ} (N : GateIndex n T → Prop)
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (s : {s : PortSlot n T // ¬ retainedSlot N s}) :
    (match tracedSlotEquiv N s with
      | .inl i => b i
      | .inr (g, p) => (fourPortEquiv q).symm (x g.val) p) =
      vertexAssignment r b x s.val := by
  rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
  · exact (h trivial).elim
  · rfl
  · rfl

theorem tracedGateConfiguration_restrict {n T q : ℕ} (hT : 0 < T)
    (N : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool)
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (z : {z : RealEdge (2 * n) T × Bool // ¬ retainedEndpoint hT N o z}) :
    tracedGateConfigurationEquiv hT N o ((fun g => x g.val), b) z =
      vertexAssignment r b x (orientedEndpointSlotEquiv hT o z.val) := by
  have h := tracedSlot_lookup N r b x (tracedEndpointSlotEquiv hT N o z)
  cases hs : tracedSlotEquiv N (tracedEndpointSlotEquiv hT N o z) with
  | inl i => simpa [tracedGateConfigurationEquiv, hs] using h
  | inr p =>
    rcases p with ⟨g, p⟩
    simpa [tracedGateConfigurationEquiv, hs] using h

section Graph

variable {n T q : ℕ} (hT : 0 < T)
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
variable (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
variable (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
  ¬ retainedEndpoint hT N o (e, true))

noncomputable def postRowEquiv :
    (({g : GateIndex n T // M g} → Pair q × Pair q) × (Fin (2 * n) → Fin q)) ≃
      (Selected S → Fin q) ×
        ({j : Retained S (retainedEndpoint hT N o) //
          ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q) :=
  (registerGateEquiv (Pair q × Pair q) (Fin (2 * n) → Fin q) {g // M g}).symm.trans
    (protectedMarkedRegisterEquiv hT S M N hMN o hS)

noncomputable def traceColumnEquiv :
    (({g : GateIndex n T // ¬ N g} → Pair q × Pair q) × (Fin (2 * n) → Fin q)) ≃
      (Selected S → Fin q) × (Traced S (retainedEndpoint hT N o) → Fin q) :=
  (tracedGateConfigurationEquiv hT N o).trans
    (tracedEquiv S (retainedEndpoint hT N o)
      (fun e he => ⟨retainedEndpoint_mono hT hMN o _ (hS e he).1, (hS e he).2⟩)).symm

theorem postRow_selected_value
    (m : {g : GateIndex n T // M g} → Pair q × Pair q) (r : Fin (2 * n) → Fin q)
    (e : Selected S) :
    (postRowEquiv hT S M N hMN o hS (m, r)).1 e =
      markedGateConfigurationEquiv hT M o (m, r) ⟨(e.val, false), (hS e.val e.property).1⟩ := by
  simp only [postRowEquiv, protectedMarkedRegisterEquiv, Equiv.trans_apply,
    markedRegister_configuration]
  rfl

theorem postRow_kept_value
    (m : {g : GateIndex n T // M g} → Pair q × Pair q) (r : Fin (2 * n) → Fin q)
    (j : {j : Retained S (retainedEndpoint hT N o) //
      ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j}) :
    (postRowEquiv hT S M N hMN o hS (m, r)).2 j =
      markedGateConfigurationEquiv hT M o (m, r)
        ⟨j.val.val.val, Classical.not_not.mp j.property⟩ := by
  simp only [postRowEquiv, protectedMarkedRegisterEquiv, Equiv.trans_apply,
    markedRegister_configuration]
  rfl

omit [DecidablePred M] in
theorem traceColumn_selected_value
    (p : {g : GateIndex n T // ¬ N g} → Pair q × Pair q) (b : Fin (2 * n) → Fin q)
    (e : Selected S) :
    (traceColumnEquiv hT S M N hMN o hS (p, b)).1 e =
      tracedGateConfigurationEquiv hT N o (p, b) ⟨(e.val, true), (hS e.val e.property).2⟩ := rfl

omit [DecidablePred M] in
theorem traceColumn_internal_value
    (p : {g : GateIndex n T // ¬ N g} → Pair q × Pair q) (b : Fin (2 * n) → Fin q)
    (j : Traced S (retainedEndpoint hT N o)) :
    (traceColumnEquiv hT S M N hMN o hS (p, b)).2 j =
      tracedGateConfigurationEquiv hT N o (p, b) ⟨j.val.val, j.property⟩ := rfl

def freeGateConfigurationEquiv :
    ({g : GateIndex n T // N g ∧ ¬ M g} → Pair q × Pair q) ≃
      ({j : Retained S (retainedEndpoint hT N o) //
        freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q) :=
  ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q))).symm.trans
    (Equiv.arrowCongr (freeGatePortEquiv hT S M N o hS).symm (Equiv.refl _))

omit [DecidablePred M] [DecidablePred N] in
theorem freeSlot_lookup
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (s : {s : PortSlot n T // retainedSlot N s ∧ ¬ retainedSlot M s}) :
    (fourPortEquiv q).symm (x (freeSlotEquiv M N s).1.val) (freeSlotEquiv M N s).2 =
      vertexAssignment r b x s.val := by
  rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
  · exact (h.2 trivial).elim
  · exact h.1.elim
  · rfl

omit [DecidablePred S] [DecidablePred M] [DecidablePred N] in
theorem freeGateConfiguration_restrict
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (j : {j : Retained S (retainedEndpoint hT N o) //
      freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j}) :
    freeGateConfigurationEquiv hT S M N o hS (fun g => x g.val) j =
      vertexAssignment r b x (orientedEndpointSlotEquiv hT o j.val.val.val) := by
  exact freeSlot_lookup M N r b x
    (((orientedEndpointSlotEquiv hT o).subtypeEquiv (fun _ => Iff.rfl))
      (freeEndpointSubtypeEquiv S (retainedEndpoint hT M o) (retainedEndpoint hT N o) hS j))

theorem freeRegister_configuration
    (f : {g : GateIndex n T // N g ∧ ¬ M g} → Pair q × Pair q)
    (k : {j : Retained S (retainedEndpoint hT N o) //
      ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q) :
    freeRegisterEquiv hT S M N o hS
      ((registerGateEquiv (Pair q × Pair q) _ {g : GateIndex n T // N g ∧ ¬ M g}).symm (f, k)) =
      (Equiv.piEquivPiSubtypeProd
        (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o)) (fun _ => Fin q)).symm
          (freeGateConfigurationEquiv hT S M N o hS f, k) := by
  simp only [freeRegisterEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end Graph

section ProductResource

variable {n T q : ℕ} (hT : 0 < T)
variable (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
variable [DecidablePred S] [DecidablePred R] (o : RealEdge (2 * n) T → Bool)

def vertexCutEquiv :
    (((Fin (2 * n) → Fin q) × (Fin (2 * n) → Fin q)) ×
      (GateIndex n T → Pair q × Pair q)) ≃
      ((Selected S → Fin q) × (Retained S R → Fin q)) ×
        ((Selected S → Fin q) × (Traced S R → Fin q)) :=
  (fullVertexConfigurationEquiv hT).symm.trans
    ((orientConfigEquiv o).trans (endpointEquiv S R))

/-- Exact factorization of the original vertex-ordered coefficient tensor
in the actual cut coordinates. No state or coefficient equality is supplied. -/
theorem graphCoefficient_cut_factorization
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT labels r b x =
      resourceCoefficients (fun e : Selected S => labels e.val) (remainingCoefficients labels S R)
        (vertexCutEquiv hT S R o ((r, b), x)).1
        (vertexCutEquiv hT S R o ((r, b), x)).2 := by
  rw [← orientedCoefficients_factorization labels S R o]
  unfold graphCoefficient orientedCoefficients vertexCutEquiv
  simp only [Equiv.trans_apply, Prod.mk.eta, Equiv.symm_apply_apply]

end ProductResource

section CombinedCoordinates

variable {n T q : ℕ} (hT : 0 < T)
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
variable (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
variable (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
  ¬ retainedEndpoint hT N o (e, true))

noncomputable def mergedRow
    (f : {g : GateIndex n T // N g ∧ ¬ M g} → Pair q × Pair q)
    (mr : ({g : GateIndex n T // M g} → Pair q × Pair q) × (Fin (2 * n) → Fin q)) :
    (Selected S → Fin q) × (Retained S (retainedEndpoint hT N o) → Fin q) :=
  let row := postRowEquiv hT S M N hMN o hS mr
  (row.1, (Equiv.piEquivPiSubtypeProd
    (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o))
      (fun _ => Fin q)).symm (freeGateConfigurationEquiv hT S M N o hS f, row.2))

/-- The full vertex ordering and the protected/free/traced ordering are
proved equal as literal endpoint assignments. -/
theorem vertexCut_partition
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    vertexCutEquiv hT S (retainedEndpoint hT N o) o ((r, b), x) =
      (mergedRow hT S M N hMN o hS (fun g => x g.val) ((fun g => x g.val), r),
        traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)) := by
  apply Prod.ext
  · apply Prod.ext
    · funext e
      change (fullVertexConfigurationEquiv hT).symm ((r, b), x) (flipEndpoint o (e.val, false)) =
        (postRowEquiv hT S M N hMN o hS ((fun g => x g.val), r)).1 e
      rw [fullVertex_configuration, postRow_selected_value, markedGateConfiguration_restrict]
      rfl
    · funext j
      change (fullVertexConfigurationEquiv hT).symm ((r, b), x) (flipEndpoint o j.val.val) =
        (if h : freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j then
          freeGateConfigurationEquiv hT S M N o hS (fun g => x g.val) ⟨j, h⟩
        else (postRowEquiv hT S M N hMN o hS ((fun g => x g.val), r)).2 ⟨j, h⟩)
      rw [fullVertex_configuration]
      by_cases hj : freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j
      · rw [dif_pos hj, freeGateConfiguration_restrict]
        rfl
      · rw [dif_neg hj, postRow_kept_value, markedGateConfiguration_restrict]
        rfl
  · apply Prod.ext
    · funext e
      change (fullVertexConfigurationEquiv hT).symm ((r, b), x) (flipEndpoint o (e.val, true)) =
        (traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)).1 e
      rw [fullVertex_configuration, traceColumn_selected_value, tracedGateConfiguration_restrict]
      rfl
    · funext j
      change (fullVertexConfigurationEquiv hT).symm ((r, b), x) (flipEndpoint o j.val.val) =
        (traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)).2 j
      rw [fullVertex_configuration, traceColumn_internal_value, tracedGateConfiguration_restrict]
      rfl

theorem original_coefficient_partition
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT labels r b x =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (remainingCoefficients labels S (retainedEndpoint hT N o))
          (mergedRow hT S M N hMN o hS (fun g => x g.val) ((fun g => x g.val), r))
          (traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)) := by
  rw [graphCoefficient_cut_factorization hT S (retainedEndpoint hT N o) o,
    vertexCut_partition hT S M N hMN o hS]

end CombinedCoordinates

section PhysicalFreeContraction

open Research.QuantumGateMeasure Research.QuantumPartitionContraction
open Research.QuantumGraphMultinorm Kronecker

variable {n T q : ℕ} (hT : 0 < T)
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
variable (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
variable (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
  ¬ retainedEndpoint hT N o (e, true))
variable (labels : RealEdge (2 * n) T → Option (Fin q))
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]

local instance physicalEdgeDecEq : DecidableEq (RealEdge (2 * n) T) := by infer_instance
local instance endpointDecEq : DecidableEq (RealEdge (2 * n) T × Bool) := by infer_instance
local instance restEndpointDecEq : DecidableEq (RestEnd S) := by infer_instance
local instance tracedEndpointDecEq :
    DecidableEq (Research.QuantumGraphResource.Traced S (retainedEndpoint hT N o)) := by infer_instance

noncomputable def postCutCoefficient (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    Matrix ((Selected S → Fin q) × InternalKept (q := q) hT S M N o)
      ((Selected S → Fin q) × (Research.QuantumGraphResource.Traced S (retainedEndpoint hT N o) → Fin q)) ℂ :=
  resourceCoefficients (fun e : Selected S => labels e.val)
    (graphFreeCoefficients hT labels S M N o hS
      (gateSamples {g : GateIndex n T // N g ∧ ¬ M g} (fun g => U g.val)))

/-- The physical free Choi contraction of the original graph tensor is
exactly the protected cut tensor times the actual internal free output,
up to the explicit retained and traced coordinate bijections. -/
theorem postChoi_eq_cut_submatrix (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    postChoiCoefficient M N (graphCoefficient hT labels) U =
      (postCutCoefficient hT S M N o hS labels U).submatrix
        (postRowEquiv hT S M N hMN o hS) (traceColumnEquiv hT S M N hMN o hS) := by
  ext mr pb
  rcases mr with ⟨m, r⟩
  rcases pb with ⟨p, b⟩
  let rr := postRowEquiv hT S M N hMN o hS (m, r)
  let cc := traceColumnEquiv hT S M N hMN o hS (p, b)
  change (∑ f : Free M N → Pair q × Pair q,
      graphCoefficient hT labels r b (joinConfig M N (f, (m, p))) *
        ∏ g : Free M N, choiBra (U g.val).val (f g).1 (f g).2) =
    cutAmplitude (fun e : Selected S => labels e.val) rr.1 cc.1 *
      graphFreeCoefficients hT labels S M N o hS
        (gateSamples (Free M N) (fun g => U g.val)) rr.2 cc.2
  unfold graphFreeCoefficients
  rw [freeOutput_indexed]
  simp only [Matrix.submatrix_apply, Equiv.refl_apply, freeRegister_configuration]
  simp_rw [original_coefficient_partition hT S M N hMN o hS]
  simp only [joinConfig_free, joinConfig_marked, joinConfig_traced M N hMN]
  simp only [resourceCoefficients, mergedRow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change (cutAmplitude (fun e : Selected S => labels e.val) rr.1 cc.1 *
    remainingCoefficients labels S (retainedEndpoint hT N o)
      ((Equiv.piEquivPiSubtypeProd
        (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o))
          (fun _ => Fin q)).symm (freeGateConfigurationEquiv hT S M N o hS f, rr.2)) cc.2) *
      (∏ g : Free M N, choiBra (U g.val).val (f g).1 (f g).2) = _
  ring

theorem postChoi_gram (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    postChoiCoefficient M N (graphCoefficient hT labels) U *
        (postChoiCoefficient M N (graphCoefficient hT labels) U).conjTranspose =
      (postCutCoefficient hT S M N o hS labels U *
        (postCutCoefficient hT S M N o hS labels U).conjTranspose).submatrix
          (postRowEquiv hT S M N hMN o hS) (postRowEquiv hT S M N hMN o hS) := by
  rw [postChoi_eq_cut_submatrix hT S M N hMN o hS labels,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

/-- Equality of the actual post-free Gram state and the state used in the
proved norm estimate, including its complete marked/reference basis order. -/
theorem temporalDensity_eq_postChoiGram (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    temporalDensity hT labels S M N o hS hMN
        (gateSamples (Free M N) (fun g => U g.val)) =
      (postChoiCoefficient M N (graphCoefficient hT labels) U *
        (postChoiCoefficient M N (graphCoefficient hT labels) U).conjTranspose).submatrix
          (registerGateEquiv (Pair q × Pair q) (Fin (2 * n) → Fin q) (Marked M))
          (registerGateEquiv (Pair q × Pair q) (Fin (2 * n) → Fin q) (Marked M)) := by
  rw [postChoi_gram hT S M N hMN o hS labels]
  ext a b
  simp only [Matrix.submatrix_apply, postRowEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The original mixed physical/centered/trace network is exactly the
recursive tensor map whose quantum norm has been proved. -/
theorem actual_network_eq_tensorOutput (hq : 0 < q)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    contractionMultilinear (graphCoefficient hT labels) (physicalPartitionEffect M N U) =
      tensorOutput Research.ChoiHilbertNorm.centeredChoi (Fintype.card (Marked M))
        (temporalDensity hT labels S M N o hS hMN
          (gateSamples (Free M N) (fun g => U g.val)))
        (gateSamples (Marked M) (fun g => U g.val)) := by
  have hdual : dualEffect (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false) =
      Research.ChoiHilbertNorm.centeredChoi := by
    funext X V
    exact dualEffect_centeredChoi X V
  rw [actual_partition_contraction M N hq hMN]
  ext r s
  have ht := tensorOutput_indexed
    (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false)
    (temporalDensity hT labels S M N o hS hMN
      (gateSamples (Free M N) (fun g => U g.val)))
    (fun g : Marked M => U g.val) r s
  rw [hdual] at ht
  rw [ht]
  simp only [temporalDensity_eq_postChoiGram hT S M N hMN o hS labels U,
    Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem compressed_network_eq_interfaceOutput {D : Type} [Fintype D] [DecidableEq D]
    (hq : 0 < q) (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) :
    Research.HaarCompression.haarCompression P
        (contractionMultilinear (graphCoefficient hT labels) (physicalPartitionEffect M N U)) V =
      Research.QuantumMultinorm.interfaceOutput P (Fintype.card (Marked M))
        (temporalDensity hT labels S M N o hS hMN
          (gateSamples (Free M N) (fun g => U g.val)))
        (gateSamples (Marked M) (fun g => U g.val), V) := by
  rw [actual_network_eq_tensorOutput hT S M N hMN o hS labels hq]
  rfl

end PhysicalFreeContraction

end Research.QuantumGraphReassociation
