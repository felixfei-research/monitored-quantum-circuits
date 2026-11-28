import Research.QuantumVertexRegister

/-!
# Canonical spatial output-half and gate registers

The retained boundary is the actual left output half. Input references and
right outputs are traced. All free and marked four-port gate coordinates
are obtained from the same proved physical endpoint inventory equivalence.
-/

namespace Research.QuantumSpatialRegister

open Research.QuantumGraphResource Research.QuantumVertexRegister
open Research.QuantumTensorization Research.HaarChoiCore Research.BrickworkGeometry

attribute [local instance] Classical.propDecidable

def retainedSlot {n T : ℕ} (M : GateIndex n T → Prop) : PortSlot n T → Prop
  | .inl (.inl _) => False
  | .inl (.inr i) => i.val < n
  | .inr (g, _) => M g

instance retainedSlot_decidable {n T : ℕ} (M : GateIndex n T → Prop) [DecidablePred M] :
    DecidablePred (retainedSlot M) := fun s => by
  rcases s with (i | i) | ⟨g, p⟩ <;> dsimp [retainedSlot] <;> infer_instance

def retainedSlotEquiv {n T : ℕ} (M : GateIndex n T → Prop) :
    {s : PortSlot n T // retainedSlot M s} ≃
      Fin n ⊕ ({g : GateIndex n T // M g} × (Bool × Bool)) where
  toFun s := match s with
    | ⟨.inl (.inl _), h⟩ => False.elim h
    | ⟨.inl (.inr i), h⟩ => .inl ⟨i.val, h⟩
    | ⟨.inr (g, p), h⟩ => .inr (⟨g, h⟩, p)
  invFun s := match s with
    | .inl i => ⟨.inl (.inr ⟨i.val, by have := i.isLt; omega⟩), i.isLt⟩
    | .inr (g, p) => ⟨.inr (g.val, p), g.property⟩
  left_inv s := by
    rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
    · exact h.elim
    · rfl
    · rfl
  right_inv s := by
    rcases s with i | ⟨g, p⟩ <;> rfl

def retainedEndpoint {n T : ℕ} (hT : 0 < T) (M : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool) (z : RealEdge (2 * n) T × Bool) : Prop :=
  retainedSlot M (endpointSlotEquiv hT (flipEndpoint o z))

instance retainedEndpoint_decidable {n T : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) [DecidablePred M] (o : RealEdge (2 * n) T → Bool) :
    DecidablePred (retainedEndpoint hT M o) := fun _ =>
  inferInstanceAs (Decidable (retainedSlot M _))

def retainedEndpointSlotEquiv {n T : ℕ} (hT : 0 < T) (M : GateIndex n T → Prop)
    (o : RealEdge (2 * n) T → Bool) :
    {z : RealEdge (2 * n) T × Bool // retainedEndpoint hT M o z} ≃
      {s : PortSlot n T // retainedSlot M s} :=
  (orientedEndpointSlotEquiv hT o).subtypeEquiv (fun _ => Iff.rfl)

/-- The output-half Hilbert space is exactly Fin n → Fin q, with the
four-port gate factors ordered by the actual finite gate inventory. -/
noncomputable def markedRegisterEquiv {n T q : ℕ} (hT : 0 < T)
    (M : GateIndex n T → Prop) [DecidablePred M] (o : RealEdge (2 * n) T → Bool) :
    Register (Pair q × Pair q) (Fin n → Fin q) (Fintype.card {g // M g}) ≃
      ({z : RealEdge (2 * n) T × Bool // retainedEndpoint hT M o z} → Fin q) :=
  (registerGateEquiv (Pair q × Pair q) (Fin n → Fin q) {g // M g}).trans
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
  · exact False.elim
  · exact id
  · exact hMN g

def freeSlotEquiv {n T : ℕ} (M N : GateIndex n T → Prop) :
    {s : PortSlot n T // retainedSlot N s ∧ ¬ retainedSlot M s} ≃
      {g : GateIndex n T // N g ∧ ¬ M g} × (Bool × Bool) where
  toFun s := match s with
    | ⟨.inl (.inl _), h⟩ => False.elim h.1
    | ⟨.inl (.inr _), h⟩ => False.elim (h.2 h.1)
    | ⟨.inr (g, p), h⟩ => (⟨g, h⟩, p)
  invFun s := ⟨.inr (s.1.val, s.2), s.1.property⟩
  left_inv s := by
    rcases s with ⟨(i | i) | ⟨g, p⟩, h⟩
    · exact h.1.elim
    · exact (h.2 h.1).elim
    · rfl
  right_inv _ := rfl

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

/-- The remaining protected register is identified with the actual output
half and physical marked gates. There is no supplied boundary isomorphism. -/
noncomputable def protectedMarkedRegisterEquiv {n T q : ℕ} (hT : 0 < T)
    (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
    [DecidablePred S] [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
    (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
      ¬ retainedEndpoint hT N o (e, true)) :
    Register (Pair q × Pair q) (Fin n → Fin q) (Fintype.card {g // M g}) ≃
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

end Research.QuantumSpatialRegister
