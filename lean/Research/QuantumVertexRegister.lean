import Research.QuantumGraphResource
import Research.QuantumTensorization

/-!
# Canonical four-port quantum registers of the actual brick-wall graph

The actual active wire inventory is paired into the two sites of each valid
matching gate. Incoming and outgoing physical endpoints then give exactly
four ports, with reference and output boundary ports kept separately.
-/

namespace Research.QuantumVertexRegister

open Research.BrickworkMasks Research.BrickworkWireEquiv Research.BrickworkGeometry
open Research.QuantumGraphResource Research.QuantumTensorization

abbrev GateIndex (n T : ℕ) :=
  {g : Fin T × Fin (2 * n) // g.2.val % 2 = g.1.val % 2 ∧ g.2.val + 1 < 2 * n}

def gateOfWire {n T : ℕ} (w : Wire (2 * n) T) : GateIndex n T :=
  ⟨(w.val.1, gateLeftFin w.val.1.val w.val.2),
    (active_gate_valid w.val.2.isLt w.property).1,
    (active_gate_valid w.val.2.isLt w.property).2.1⟩

def sideOfWire {n T : ℕ} (w : Wire (2 * n) T) : Bool :=
  decide (w.val.2.val ≠ gateLeft w.val.1.val w.val.2.val)

def wireOfGate {n T : ℕ} (g : GateIndex n T) (b : Bool) : Wire (2 * n) T := by
  let i : Fin (2 * n) := ⟨g.val.2.val + if b then 1 else 0, by
    have h := g.property.2
    cases b <;> dsimp <;> omega⟩
  refine ⟨(g.val.1, i), ?_⟩
  have h₁ := g.property.1
  have h₂ := g.property.2
  unfold active
  dsimp [i]
  cases b <;> simp <;> omega

theorem wireOfGate_left {n T : ℕ} (g : GateIndex n T) (b : Bool) :
    gateLeft (wireOfGate g b).val.1.val (wireOfGate g b).val.2.val = g.val.2.val := by
  have h₁ := g.property.1
  unfold wireOfGate gateLeft
  dsimp
  cases b <;> simp <;> omega

theorem wireOfGate_gateOfWire {n T : ℕ} (w : Wire (2 * n) T) :
    wireOfGate (gateOfWire w) (sideOfWire w) = w := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change gateLeft w.val.1.val w.val.2.val + (if sideOfWire w then 1 else 0) = w.val.2.val
    have h := (active_gate_valid w.val.2.isLt w.property).2.2
    by_cases he : w.val.2.val = gateLeft w.val.1.val w.val.2.val
    · have hn : ¬ (w.val.2.val ≠ gateLeft w.val.1.val w.val.2.val) := not_not_intro he
      have hs : sideOfWire w = false := by simp only [sideOfWire, hn, decide_false]
      simpa [hs] using he.symm
    · have hp : w.val.2.val = gateLeft w.val.1.val w.val.2.val + 1 := h.resolve_left he
      have hs : sideOfWire w = true := by simpa only [sideOfWire, decide_eq_true_eq] using he
      simpa [hs] using hp.symm

theorem gateOfWire_wireOfGate {n T : ℕ} (g : GateIndex n T) (b : Bool) :
    gateOfWire (wireOfGate g b) = g := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Fin.ext
    exact wireOfGate_left g b

theorem sideOfWire_wireOfGate {n T : ℕ} (g : GateIndex n T) (b : Bool) :
    sideOfWire (wireOfGate g b) = b := by
  unfold sideOfWire
  rw [wireOfGate_left]
  cases b <;> simp [wireOfGate]

/-- Every active physical site belongs to exactly one valid gate, and each
valid gate has exactly the two indicated site wires. -/
def wireGateEquiv (n T : ℕ) : Wire (2 * n) T ≃ GateIndex n T × Bool where
  toFun w := (gateOfWire w, sideOfWire w)
  invFun g := wireOfGate g.1 g.2
  left_inv := wireOfGate_gateOfWire
  right_inv g := Prod.ext (gateOfWire_wireOfGate g.1 g.2) (sideOfWire_wireOfGate g.1 g.2)

def endpointInventoryEquiv {L T : ℕ} (hT : 0 < T) :
    (RealEdge L T × Bool) ≃ (DepartureEdge L T ⊕ ArrivalEdge L T) where
  toFun z := if z.2 then .inr z.1 else .inl (wireInventoryEquiv hT z.1)
  invFun z := match z with
    | .inl e => ((wireInventoryEquiv hT).symm e, false)
    | .inr e => (e, true)
  left_inv z := by
    rcases z with ⟨e, b⟩
    cases b <;> simp
  right_inv z := by
    cases z <;> simp

def inventoryRegroup (A W : Type) : ((A ⊕ W) ⊕ (W ⊕ A)) ≃ ((A ⊕ A) ⊕ (W × Bool)) where
  toFun z := match z with
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr w) => .inr (w, false)
    | .inr (.inl w) => .inr (w, true)
    | .inr (.inr a) => .inl (.inr a)
  invFun z := match z with
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr a) => .inr (.inr a)
    | .inr (w, false) => .inl (.inr w)
    | .inr (w, true) => .inr (.inl w)
  left_inv z := by
    rcases z with (a | w) | (w | a) <;> rfl
  right_inv z := by
    rcases z with (a | a) | ⟨w, b⟩
    · rfl
    · rfl
    · cases b <;> rfl

abbrev PortSlot (n T : ℕ) := (Fin (2 * n) ⊕ Fin (2 * n)) ⊕ (GateIndex n T × (Bool × Bool))

/-- Gate port booleans are (input/output direction, left/right site), with
false direction denoting the gate's outgoing endpoint. -/
def endpointSlotEquiv {n T : ℕ} (hT : 0 < T) : (RealEdge (2 * n) T × Bool) ≃ PortSlot n T :=
  (endpointInventoryEquiv hT).trans
    ((inventoryRegroup (Fin (2 * n)) (Wire (2 * n) T)).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (wireGateEquiv n T) (Equiv.refl Bool))).trans
        (Equiv.sumCongr (Equiv.refl _)
          ((Equiv.prodAssoc (GateIndex n T) Bool Bool).trans
            (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm Bool Bool))))))

def portVertex {n T : ℕ} : PortSlot n T → Vertex (2 * n) T
  | .inl (.inl i) => .input i
  | .inl (.inr i) => .output i
  | .inr (g, _) => .gate g.val.1 g.val.2

theorem endpointSlot_vertex {n T : ℕ} (hT : 0 < T) (z : RealEdge (2 * n) T × Bool) :
    portVertex (endpointSlotEquiv hT z) = endpointVertex edgeEnds z := by
  rcases z with ⟨e, b⟩
  cases b
  · have he := congrArg Prod.fst (wireInventory_preserves_ends hT e)
    cases hd : wireInventoryEquiv hT e with
    | inl i =>
      simpa [endpointSlotEquiv, endpointInventoryEquiv, inventoryRegroup, portVertex,
        endpointVertex, departureEnds, hd] using he
    | inr w =>
      simpa [endpointSlotEquiv, endpointInventoryEquiv, inventoryRegroup, portVertex,
        endpointVertex, departureEnds, hd, wireGateEquiv, gateOfWire] using he
  · cases e with
    | inl w => rfl
    | inr i => rfl

open Research.HaarChoiCore

/-- The ordering is outgoing left/right, then incoming left/right, exactly
the two matrix indices of the Choi covector. -/
def fourPortEquiv (q : ℕ) : ((Bool × Bool) → Fin q) ≃ Pair q × Pair q where
  toFun x := ((x (false, false), x (false, true)), (x (true, false), x (true, true)))
  invFun x p := if p.1 then (if p.2 then x.2.2 else x.2.1)
    else (if p.2 then x.1.2 else x.1.1)
  left_inv x := by
    funext p
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl
  right_inv x := rfl

/-- The full edge endpoint configuration has precisely one reference and
one output coordinate per site and one Choi register per valid gate. -/
def fullVertexConfigurationEquiv {n T q : ℕ} (hT : 0 < T) :
    ((RealEdge (2 * n) T × Bool) → Fin q) ≃
      ((Fin (2 * n) → Fin q) × (Fin (2 * n) → Fin q)) ×
        (GateIndex n T → Pair q × Pair q) :=
  (Equiv.arrowCongr (endpointSlotEquiv hT) (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _)
        ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q)))))

def registerPiEquiv (A B : Type) : (k : ℕ) → Register A B k ≃ (Fin k → A) × B
  | 0 => {
      toFun b := (Fin.elim0, b)
      invFun x := x.2
      left_inv _ := rfl
      right_inv x := by
        apply Prod.ext
        · funext i
          exact Fin.elim0 i
        · rfl }
  | k + 1 =>
      (Equiv.prodCongr (Equiv.refl A) (registerPiEquiv A B k)).trans
        ((Equiv.prodAssoc A (Fin k → A) B).symm.trans
          (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (k + 1) => A)) (Equiv.refl B)))

/-- Enumeration is derived from the actual finite gate subtype. -/
noncomputable def registerGateEquiv (A B G : Type) [Fintype G] :
    Register A B (Fintype.card G) ≃ (G → A) × B :=
  (registerPiEquiv A B (Fintype.card G)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Fintype.equivFin G).symm (Equiv.refl A))
      (Equiv.refl B))

def retainedSlot {n T : ℕ} (M : GateIndex n T → Prop) : PortSlot n T → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr (g, _) => M g

instance retainedSlot_decidable {n T : ℕ} (M : GateIndex n T → Prop) [DecidablePred M] :
    DecidablePred (retainedSlot M) := fun s => by
  rcases s with (i | i) | ⟨g, p⟩ <;> dsimp [retainedSlot] <;> infer_instance

def retainedSlotEquiv {n T : ℕ} (M : GateIndex n T → Prop) :
    {s : PortSlot n T // retainedSlot M s} ≃
      Fin (2 * n) ⊕ ({g : GateIndex n T // M g} × (Bool × Bool)) where
  toFun s := match s with
    | ⟨.inl (.inl i), _⟩ => .inl i
    | ⟨.inl (.inr _), h⟩ => False.elim h
    | ⟨.inr (g, p), h⟩ => .inr (⟨g, h⟩, p)
  invFun s := match s with
    | .inl i => ⟨.inl (.inl i), trivial⟩
    | .inr (g, p) => ⟨.inr (g.val, p), g.property⟩
  left_inv s := by
    rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
    · rfl
    · exact h.elim
    · rfl
  right_inv s := by
    rcases s with i | ⟨g, p⟩ <;> rfl

/-- The oriented retained endpoint predicate is defined from physical gate
ports. It includes the reference boundary and exactly the indicated gates. -/
def retainedEndpoint {n T : ℕ} (hT : 0 < T) (M : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool) (z : RealEdge (2 * n) T × Bool) : Prop :=
  retainedSlot M (endpointSlotEquiv hT (flipEndpoint o z))

instance retainedEndpoint_decidable {n T : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) [DecidablePred M] (o : RealEdge (2 * n) T → Bool) :
    DecidablePred (retainedEndpoint hT M o) := fun _ =>
  inferInstanceAs (Decidable (retainedSlot M _))

def orientedEndpointSlotEquiv {n T : ℕ} (hT : 0 < T)
    (o : RealEdge (2 * n) T → Bool) :
    (RealEdge (2 * n) T × Bool) ≃ PortSlot n T :=
  ({ toFun := flipEndpoint o
     invFun := flipEndpoint o
     left_inv := flipEndpoint_involutive o
     right_inv := flipEndpoint_involutive o } : _ ≃ _).trans (endpointSlotEquiv hT)

def retainedEndpointSlotEquiv {n T : ℕ} (hT : 0 < T) (M : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool) :
    {z : RealEdge (2 * n) T × Bool // retainedEndpoint hT M o z} ≃
      {s : PortSlot n T // retainedSlot M s} :=
  (orientedEndpointSlotEquiv hT o).subtypeEquiv (fun _ => Iff.rfl)

/-- A canonical basis bijection for the retained reference and all marked
four-port gate factors. There is no supplied dimension or register isomorphism. -/
noncomputable def markedRegisterEquiv {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) [DecidablePred M] (o : RealEdge (2 * n) T → Bool) :
    Register (Pair q × Pair q) (Fin (2 * n) → Fin q) (Fintype.card {g // M g}) ≃
      ({z : RealEdge (2 * n) T × Bool // retainedEndpoint hT M o z} → Fin q) :=
  (registerGateEquiv (Pair q × Pair q) (Fin (2 * n) → Fin q) {g // M g}).trans
    ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (Equiv.refl _)
        ((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q)))).symm.trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
          (Equiv.arrowCongr
            ((retainedEndpointSlotEquiv hT M o).trans (retainedSlotEquiv M)).symm
              (Equiv.refl _)))))

theorem retainedEndpoint_mono {n T : ℕ} (hT : 0 < T)
    {M N : GateIndex n T → Prop} (hMN : ∀ g, M g → N g)
    (o : RealEdge (2 * n) T → Bool) (z : RealEdge (2 * n) T × Bool) :
    retainedEndpoint hT M o z → retainedEndpoint hT N o z := by
  unfold retainedEndpoint
  rcases endpointSlotEquiv hT (flipEndpoint o z) with (i | i) | ⟨g, p⟩
  · exact id
  · exact False.elim
  · exact hMN g

section RetainedSplit

variable {E : Type} [Fintype E] [DecidableEq E]

def freeEndpoint (S : E → Prop) (M N : E × Bool → Prop) (j : Retained S N) : Prop :=
  ¬ M j.val.val

instance freeEndpoint_decidable (S : E → Prop) (M N : E × Bool → Prop) [DecidablePred M] :
    DecidablePred (freeEndpoint S M N) := fun _ => inferInstanceAs (Decidable (¬ M _))

/-- Keeping the endpoints which are not free recovers precisely the smaller
retained region. The map is literal endpoint identity. -/
noncomputable def keptRetainedEquiv (S : E → Prop) (M N : E × Bool → Prop)
    (hMN : ∀ z, M z → N z) :
    {j : Retained S N // ¬ freeEndpoint S M N j} ≃ Retained S M where
  toFun j := ⟨j.val.val, Classical.not_not.mp j.property⟩
  invFun j := ⟨⟨j.val, hMN j.val.val j.property⟩, not_not_intro j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype E] [DecidableEq E] in
/-- A free endpoint cannot be an endpoint of a protected selected edge:
the selected minus endpoint is in M, and the plus endpoint is outside N. -/
theorem free_endpoint_not_selected (S : E → Prop) (M N : E × Bool → Prop)
    (hS : ∀ e, S e → M (e, false) ∧ ¬ N (e, true))
    (z : E × Bool) (hN : N z) (hM : ¬ M z) : ¬ S z.1 := by
  rcases z with ⟨e, b⟩
  intro hs
  cases b
  · exact hM (hS e hs).1
  · exact (hS e hs).2 hN

def freeEndpointSubtypeEquiv (S : E → Prop) (M N : E × Bool → Prop)
    (hS : ∀ e, S e → M (e, false) ∧ ¬ N (e, true)) :
    {j : Retained S N // freeEndpoint S M N j} ≃
      {z : E × Bool // N z ∧ ¬ M z} where
  toFun j := ⟨j.val.val.val, j.val.property, j.property⟩
  invFun z := ⟨⟨⟨z.val, free_endpoint_not_selected S M N hS z.val z.property.1 z.property.2⟩,
    z.property.1⟩, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end RetainedSplit

def freeSlotEquiv {n T : ℕ} (M N : GateIndex n T → Prop) :
    {s : PortSlot n T // retainedSlot N s ∧ ¬ retainedSlot M s} ≃
      {g : GateIndex n T // N g ∧ ¬ M g} × (Bool × Bool) where
  toFun s := match s with
    | ⟨.inl (.inl _), h⟩ => False.elim (h.2 trivial)
    | ⟨.inl (.inr _), h⟩ => False.elim h.1
    | ⟨.inr (g, p), h⟩ => (⟨g, h⟩, p)
  invFun s := ⟨.inr (s.1.val, s.2), s.1.property⟩
  left_inv s := by
    rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
    · exact (h.2 trivial).elim
    · exact h.1.elim
    · rfl
  right_inv _ := rfl

/-- Canonical free endpoints: exactly four ports per free gate. Protected
edges have been excluded using the actual retained/traced incidence. -/
def freeGatePortEquiv {n T : ℕ} (hT : 0 < T)
    (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool)
    (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
      ¬ retainedEndpoint hT N o (e, true)) :
    {j : Retained S (retainedEndpoint hT N o) //
      freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} ≃
      {g : GateIndex n T // N g ∧ ¬ M g} × (Bool × Bool) :=
  (freeEndpointSubtypeEquiv S _ _ hS).trans
    (((orientedEndpointSlotEquiv hT o).subtypeEquiv (fun _ => Iff.rfl)).trans
      (freeSlotEquiv M N))

/-- Register ordering for actual free gate contractions on the internal
resource; neither a dimension equality nor a free-subsystem bijection is
provided as a premise. -/
noncomputable def freeRegisterEquiv {n T q : ℕ} (hT : 0 < T)
    (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
    [DecidablePred S] [DecidablePred M] [DecidablePred N]
    (o : RealEdge (2 * n) T → Bool)
    (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
      ¬ retainedEndpoint hT N o (e, true)) :
    Register (Pair q × Pair q)
      ({j : Retained S (retainedEndpoint hT N o) //
        ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q)
      (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g}) ≃
        (Retained S (retainedEndpoint hT N o) → Fin q) := by
  classical
  exact (registerGateEquiv _ _ {g : GateIndex n T // N g ∧ ¬ M g}).trans
    ((Equiv.prodCongr
      (((Equiv.curry _ _ _).trans (Equiv.piCongrRight (fun _ => fourPortEquiv q))).symm.trans
        (Equiv.arrowCongr (freeGatePortEquiv hT S M N o hS).symm (Equiv.refl _)))
      (Equiv.refl _)).trans
        (Equiv.piEquivPiSubtypeProd
          (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o))
          (fun _ => Fin q)).symm)

/-- Register ordering after the free measurements. This is the concrete
coordinate map needed to insert the graph resource into the multi-interface
Schatten norm theorem. -/
noncomputable def protectedMarkedRegisterEquiv {n T q : ℕ} (hT : 0 < T)
    (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
    [DecidablePred S] [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
    (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
      ¬ retainedEndpoint hT N o (e, true)) :
    Register (Pair q × Pair q) (Fin (2 * n) → Fin q) (Fintype.card {g // M g}) ≃
      (Selected S → Fin q) ×
        ({j : Retained S (retainedEndpoint hT N o) //
          ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q) := by
  classical
  let hsub := retainedEndpoint_mono hT hMN o
  exact (markedRegisterEquiv hT M o).trans
    ((retainedEquiv S (retainedEndpoint hT M o)
      (fun e he => ⟨(hS e he).1, fun hr => (hS e he).2 (hsub _ hr)⟩)).symm.trans
        (Equiv.prodCongr (Equiv.refl _)
          (Equiv.arrowCongr
            (keptRetainedEquiv S (retainedEndpoint hT M o) (retainedEndpoint hT N o) hsub).symm
              (Equiv.refl _))))

end Research.QuantumVertexRegister
