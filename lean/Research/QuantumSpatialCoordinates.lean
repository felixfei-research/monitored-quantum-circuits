import Research.QuantumSpatialMultinorm
import Research.QuantumCylinderNetwork
import Research.QuantumContractionOrder
import Research.QuantumPartitionContraction

/-!
# Explicit spatial vertex, cut and free-register coordinates

The retained boundary consists of the left output half. The traced boundary
consists of all pure auxiliary inputs and the right output half. Every
coefficient is evaluated from the actual physical endpoint assignment.
-/

namespace Research.QuantumSpatialCoordinates

attribute [local instance] Classical.propDecidable

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTensorization
open Research.QuantumGraphResource Research.QuantumSpatialRegister
open Research.QuantumVertexRegister (GateIndex PortSlot endpointSlotEquiv orientedEndpointSlotEquiv
  fourPortEquiv registerGateEquiv freeEndpoint freeEndpointSubtypeEquiv)
open Research.QuantumCylinderNetwork Research.QuantumContractionOrder
open Research.BrickworkGeometry

abbrev TraceBoundary (n : ℕ) := Fin (2 * n) ⊕ Fin n

def vertexAssignment {n T q : ℕ} (r : Fin n → Fin q) (b : TraceBoundary n → Fin q)
    (x : GateIndex n T → Pair q × Pair q) : PortSlot n T → Fin q
  | .inl (.inl i) => b (.inl i)
  | .inl (.inr i) => if h : i.val < n then r ⟨i.val, h⟩
      else b (.inr ⟨i.val - n, by have := i.isLt; omega⟩)
  | .inr (g, p) => (fourPortEquiv q).symm (x g) p

def vertexConfiguration {n T q : ℕ} (hT : 0 < T) (r : Fin n → Fin q)
    (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (z : RealEdge (2 * n) T × Bool) : Fin q :=
  vertexAssignment r b x (endpointSlotEquiv hT z)

noncomputable def graphCoefficient {n T q : ℕ} (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q) : ℂ :=
  Research.QuantumSpatialResource.productAmplitude hq α labels (vertexConfiguration hT r b x)

def markedGateConfigurationEquiv {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool) :
    (({g : GateIndex n T // M g} → Pair q × Pair q) × (Fin n → Fin q)) ≃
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
    (m : {g : GateIndex n T // M g} → Pair q × Pair q) (r : Fin n → Fin q) :
    markedRegisterEquiv hT M o
      ((registerGateEquiv (Pair q × Pair q) (Fin n → Fin q) {g // M g}).symm (m, r)) =
      markedGateConfigurationEquiv hT M o (m, r) := by
  simp only [markedRegisterEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem retainedSlot_lookup {n T q : ℕ} (M : GateIndex n T → Prop)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (s : {s : PortSlot n T // retainedSlot M s}) :
    (match retainedSlotEquiv M s with
      | .inl i => r i
      | .inr (g, p) => (fourPortEquiv q).symm (x g.val) p) =
      vertexAssignment r b x s.val := by
  rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
  · exact h.elim
  · change i.val < n at h
    simp [retainedSlotEquiv, vertexAssignment, h]
  · rfl

theorem markedGateConfiguration_restrict {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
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
      TraceBoundary n ⊕ ({g : GateIndex n T // ¬ N g} × (Bool × Bool)) where
  toFun s := match s with
    | ⟨.inl (.inl i), _⟩ => .inl (.inl i)
    | ⟨.inl (.inr i), h⟩ => .inl (.inr ⟨i.val - n, by have := i.isLt; omega⟩)
    | ⟨.inr (g, p), h⟩ => .inr (⟨g, h⟩, p)
  invFun s := match s with
    | .inl (.inl i) => ⟨.inl (.inl i), not_false⟩
    | .inl (.inr i) => ⟨.inl (.inr ⟨n + i.val, by have := i.isLt; omega⟩), by
        change ¬ n + i.val < n; omega⟩
    | .inr (g, p) => ⟨.inr (g.val, p), g.property⟩
  left_inv s := by
    rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
    · rfl
    · apply Subtype.ext
      apply congrArg (fun j => Sum.inl (Sum.inr j))
      apply Fin.ext
      change n + (i.val - n) = i.val
      change ¬ i.val < n at h
      omega
    · rfl
  right_inv s := by
    rcases s with (i | i) | ⟨g, p⟩
    · rfl
    · apply congrArg (fun j => Sum.inl (Sum.inr j))
      apply Fin.ext
      change n + i.val - n = i.val
      omega
    · rfl

def tracedEndpointSlotEquiv {n T : ℕ} (hT : 0 < T) (N : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool) :
    {z : RealEdge (2 * n) T × Bool // ¬ retainedEndpoint hT N o z} ≃
      {s : PortSlot n T // ¬ retainedSlot N s} :=
  (orientedEndpointSlotEquiv hT o).subtypeEquiv (fun _ => Iff.rfl)

def tracedGateConfigurationEquiv {n T q : ℕ} (hT : 0 < T)
    (N : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool) :
    (({g : GateIndex n T // ¬ N g} → Pair q × Pair q) × (TraceBoundary n → Fin q)) ≃
      ({z : RealEdge (2 * n) T × Bool // ¬ retainedEndpoint hT N o z} → Fin q) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q)))).symm.trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
          (Equiv.arrowCongr
            ((tracedEndpointSlotEquiv hT N o).trans (tracedSlotEquiv N)).symm
              (Equiv.refl _))))

theorem tracedSlot_lookup {n T q : ℕ} (N : GateIndex n T → Prop)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (s : {s : PortSlot n T // ¬ retainedSlot N s}) :
    (match tracedSlotEquiv N s with
      | .inl i => b i
      | .inr (g, p) => (fourPortEquiv q).symm (x g.val) p) =
      vertexAssignment r b x s.val := by
  rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
  · rfl
  · change ¬ i.val < n at h
    simp [tracedSlotEquiv, vertexAssignment, h]
  · rfl

theorem tracedGateConfiguration_restrict {n T q : ℕ} (hT : 0 < T)
    (N : GateIndex n T → Prop) (o : RealEdge (2 * n) T → Bool)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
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
    (({g : GateIndex n T // M g} → Pair q × Pair q) × (Fin n → Fin q)) ≃
      (Selected S → Fin q) ×
        ({j : Retained S (retainedEndpoint hT N o) //
          ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q) :=
  (registerGateEquiv (Pair q × Pair q) (Fin n → Fin q) {g // M g}).symm.trans
    (protectedMarkedRegisterEquiv hT S M N hMN o hS)

noncomputable def traceColumnEquiv :
    (({g : GateIndex n T // ¬ N g} → Pair q × Pair q) × (TraceBoundary n → Fin q)) ≃
      (Selected S → Fin q) × (Traced S (retainedEndpoint hT N o) → Fin q) :=
  (tracedGateConfigurationEquiv hT N o).trans
    (tracedEquiv S (retainedEndpoint hT N o)
      (fun e he => ⟨retainedEndpoint_mono hT hMN o _ (hS e he).1, (hS e he).2⟩)).symm

theorem postRow_selected_value
    (m : {g : GateIndex n T // M g} → Pair q × Pair q) (r : Fin n → Fin q)
    (e : Selected S) :
    (postRowEquiv hT S M N hMN o hS (m, r)).1 e =
      markedGateConfigurationEquiv hT M o (m, r) ⟨(e.val, false), (hS e.val e.property).1⟩ := by
  simp only [postRowEquiv, protectedMarkedRegisterEquiv, Equiv.trans_apply,
    markedRegister_configuration]
  rfl

theorem postRow_kept_value
    (m : {g : GateIndex n T // M g} → Pair q × Pair q) (r : Fin n → Fin q)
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
    (p : {g : GateIndex n T // ¬ N g} → Pair q × Pair q) (b : TraceBoundary n → Fin q)
    (e : Selected S) :
    (traceColumnEquiv hT S M N hMN o hS (p, b)).1 e =
      tracedGateConfigurationEquiv hT N o (p, b) ⟨(e.val, true), (hS e.val e.property).2⟩ := rfl

omit [DecidablePred M] in
theorem traceColumn_internal_value
    (p : {g : GateIndex n T // ¬ N g} → Pair q × Pair q) (b : TraceBoundary n → Fin q)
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
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
    (s : {s : PortSlot n T // retainedSlot N s ∧ ¬ retainedSlot M s}) :
    (fourPortEquiv q).symm (x (freeSlotEquiv M N s).1.val) (freeSlotEquiv M N s).2 =
      vertexAssignment r b x s.val := by
  rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
  · exact h.1.elim
  · exact (h.2 h.1).elim
  · rfl

omit [DecidablePred S] [DecidablePred M] [DecidablePred N] in
theorem freeGateConfiguration_restrict
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q)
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

def vertexCutCoordinates
    (z : ((Fin n → Fin q) × (TraceBoundary n → Fin q)) × (GateIndex n T → Pair q × Pair q)) :
    ((Selected S → Fin q) × (Retained S R → Fin q)) ×
      ((Selected S → Fin q) × (Traced S R → Fin q)) :=
  endpointEquiv S R ((orientConfigEquiv o) (vertexConfiguration hT z.1.1 z.1.2 z.2))

/-- The original spatial vertex coefficient is the actual protected cut
factor times the explicitly constructed internal product-input factor. -/
theorem graphCoefficient_cut_factorization (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (hSpatial : ∀ e, S e → spatialEdge e) (ho : ∀ e, ¬ spatialEdge e → o e = false)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT hq α labels r b x =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (Research.QuantumSpatialResource.remainingCoefficients hq α labels S R)
          (vertexCutCoordinates hT S R o ((r, b), x)).1
          (vertexCutCoordinates hT S R o ((r, b), x)).2 := by
  rw [← Research.QuantumSpatialResource.orientedCoefficients_factorization hq α labels S R hSpatial o ho]
  unfold graphCoefficient Research.QuantumSpatialResource.orientedCoefficients vertexCutCoordinates
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]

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
    (mr : ({g : GateIndex n T // M g} → Pair q × Pair q) × (Fin n → Fin q)) :
    (Selected S → Fin q) × (Retained S (retainedEndpoint hT N o) → Fin q) :=
  let row := postRowEquiv hT S M N hMN o hS mr
  (row.1, (Equiv.piEquivPiSubtypeProd
    (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o))
      (fun _ => Fin q)).symm (freeGateConfigurationEquiv hT S M N o hS f, row.2))

/-- The full vertex ordering and the protected/free/traced ordering are
proved equal as literal endpoint assignments. -/
theorem vertexCut_partition
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    vertexCutCoordinates hT S (retainedEndpoint hT N o) o ((r, b), x) =
      (mergedRow hT S M N hMN o hS (fun g => x g.val) ((fun g => x g.val), r),
        traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)) := by
  apply Prod.ext
  · apply Prod.ext
    · funext e
      change (vertexConfiguration hT r b x) (flipEndpoint o (e.val, false)) =
        (postRowEquiv hT S M N hMN o hS ((fun g => x g.val), r)).1 e
      rw [vertexConfiguration, postRow_selected_value, markedGateConfiguration_restrict]
      rfl
    · funext j
      change (vertexConfiguration hT r b x) (flipEndpoint o j.val.val) =
        (if h : freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j then
          freeGateConfigurationEquiv hT S M N o hS (fun g => x g.val) ⟨j, h⟩
        else (postRowEquiv hT S M N hMN o hS ((fun g => x g.val), r)).2 ⟨j, h⟩)
      rw [vertexConfiguration]
      by_cases hj : freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j
      · rw [dif_pos hj, freeGateConfiguration_restrict]
        rfl
      · rw [dif_neg hj, postRow_kept_value, markedGateConfiguration_restrict]
        rfl
  · apply Prod.ext
    · funext e
      change (vertexConfiguration hT r b x) (flipEndpoint o (e.val, true)) =
        (traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)).1 e
      rw [vertexConfiguration, traceColumn_selected_value, tracedGateConfiguration_restrict]
      rfl
    · funext j
      change (vertexConfiguration hT r b x) (flipEndpoint o j.val.val) =
        (traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)).2 j
      rw [vertexConfiguration, traceColumn_internal_value, tracedGateConfiguration_restrict]
      rfl


theorem original_coefficient_partition (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (hSpatial : ∀ e, S e → spatialEdge e) (ho : ∀ e, ¬ spatialEdge e → o e = false)
    (r : Fin n → Fin q) (b : TraceBoundary n → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT hq α labels r b x =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (Research.QuantumSpatialResource.remainingCoefficients hq α labels S (retainedEndpoint hT N o))
          (mergedRow hT S M N hMN o hS (fun g => x g.val) ((fun g => x g.val), r))
          (traceColumnEquiv hT S M N hMN o hS ((fun g => x g.val), b)) := by
  rw [graphCoefficient_cut_factorization hT S (retainedEndpoint hT N o) o hq α labels hSpatial ho,
    vertexCut_partition hT S M N hMN o hS]

end CombinedCoordinates

end Research.QuantumSpatialCoordinates
