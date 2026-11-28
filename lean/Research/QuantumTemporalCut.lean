import Research.QuantumVertexRegister
import Research.BrickworkFaceRealization
import Research.BrickworkPaths

/-!
# Deriving the temporal protected cut from actual occurring walls

Marked gates are exactly fixed negative gates. Free gates are outside the
union of the actual wall endpoint cylinders. This file supplies the geometric
incidence used by the canonical graph quantum estimate from actual wall
occurrence and the temporal input/output boundary spins.
-/

namespace Research.QuantumTemporalCut

open Research.QuantumVertexRegister Research.QuantumGraphResource
open Research.BrickworkGeometry Research.TemporalCore
open Research.BrickworkFaces Research.BrickworkFaceRealization
open scoped BigOperators

def markedGates {n T : ℕ} (fixed : Vertex (2 * n) T → Prop)
    (σ : Vertex (2 * n) T → Bool) (g : GateIndex n T) : Prop :=
  fixed (.gate g.val.1 g.val.2) ∧ σ (.gate g.val.1 g.val.2) = false

def retainedGates {n T : ℕ} (fixed : Vertex (2 * n) T → Prop)
    (σ : Vertex (2 * n) T → Bool) (g : GateIndex n T) : Prop :=
  markedGates fixed σ g ∨ ¬ fixed (.gate g.val.1 g.val.2)

theorem marked_subset_retained {n T : ℕ} (fixed : Vertex (2 * n) T → Prop)
    (σ : Vertex (2 * n) T → Bool) (g : GateIndex n T) :
    markedGates fixed σ g → retainedGates fixed σ g := Or.inl

theorem negative_fixed_slot_retained {n T : ℕ} (fixed : Vertex (2 * n) T → Prop)
    (σ : Vertex (2 * n) T → Bool) (hOut : ∀ i, σ (.output i) = true)
    (s : PortSlot n T) (hs : σ (portVertex s) = false) (hf : fixed (portVertex s)) :
    retainedSlot (markedGates fixed σ) s := by
  rcases s with (i | i) | ⟨g, p⟩
  · trivial
  · simp [portVertex, hOut] at hs
  · exact ⟨hf, hs⟩

theorem positive_fixed_slot_traced {n T : ℕ} (fixed : Vertex (2 * n) T → Prop)
    (σ : Vertex (2 * n) T → Bool) (hIn : ∀ i, σ (.input i) = false)
    (s : PortSlot n T) (hs : σ (portVertex s) = true) (hf : fixed (portVertex s)) :
    ¬ retainedSlot (retainedGates fixed σ) s := by
  rcases s with (i | i) | ⟨g, p⟩
  · simp [portVertex, hIn] at hs
  · exact id
  · intro h
    rcases h with h | h
    · exact Bool.noConfusion (h.2.symm.trans hs)
    · exact h hf

theorem oriented_endpoint_fixed {L T : ℕ} (S : RealEdge L T → Prop)
    (fixed : Vertex L T → Prop) (o : RealEdge L T → Bool)
    (hfixed : ∀ e, S e → fixed (edgeEnds e).1 ∧ fixed (edgeEnds e).2)
    (e : RealEdge L T) (he : S e) (b : Bool) :
    fixed (endpointVertex edgeEnds (flipEndpoint o (e, b))) := by
  change fixed (if (if o e then !b else b) then (edgeEnds e).2 else (edgeEnds e).1)
  cases hb : (if o e then !b else b)
  · exact (hfixed e he).1
  · exact (hfixed e he).2

/-- The cut incidence premise is obtained from fixed mixed physical edges;
it is not an additional quantum factorization hypothesis. -/
theorem selected_cut_incidence {n T : ℕ} (hT : 0 < T)
    (S : RealEdge (2 * n) T → Prop) (fixed : Vertex (2 * n) T → Prop)
    (σ : Vertex (2 * n) T → Bool)
    (hIn : ∀ i, σ (.input i) = false) (hOut : ∀ i, σ (.output i) = true)
    (hmix : ∀ e, S e → mixed edgeEnds σ e)
    (hfixed : ∀ e, S e → fixed (edgeEnds e).1 ∧ fixed (edgeEnds e).2) :
    ∀ e, S e →
      retainedEndpoint hT (markedGates fixed σ) (cutOrientation edgeEnds σ) (e, false) ∧
      ¬ retainedEndpoint hT (retainedGates fixed σ) (cutOrientation edgeEnds σ) (e, true) := by
  intro e he
  have hm := mixed_edge_orientation edgeEnds σ e (hmix e he)
  have hneg : σ (endpointVertex edgeEnds (flipEndpoint (cutOrientation edgeEnds σ) (e, false))) = false := hm.1
  have hpos : σ (endpointVertex edgeEnds (flipEndpoint (cutOrientation edgeEnds σ) (e, true))) = true := by
    have hn : σ (endpointVertex edgeEnds (flipEndpoint (cutOrientation edgeEnds σ) (e, true))) ≠ false := hm.2
    cases hb : σ (endpointVertex edgeEnds (flipEndpoint (cutOrientation edgeEnds σ) (e, true)))
    · exact False.elim (hn hb)
    · rfl
  constructor
  · apply negative_fixed_slot_retained fixed σ hOut
    · simpa only [endpointSlot_vertex] using hneg
    · simpa only [endpointSlot_vertex] using
        oriented_endpoint_fixed S fixed (cutOrientation edgeEnds σ) hfixed e he false
  · apply positive_fixed_slot_traced fixed σ hIn
    · simpa only [endpointSlot_vertex] using hpos
    · simpa only [endpointSlot_vertex] using
        oriented_endpoint_fixed S fixed (cutOrientation edgeEnds σ) hfixed e he true

def selectedCrossings {L T : ℕ} (J : Finset (Finset (Edge L T))) (e : RealEdge L T) : Prop :=
  ∃ W ∈ J, encodeRealEdge e ∈ W

def fixedWallVertex {L T : ℕ} (J : Finset (Finset (Edge L T))) (v : Vertex L T) : Prop :=
  ∃ W ∈ J, embedVertex v ∈ wallEndpoints actualEnds W

theorem selected_crossings_fixed {L T : ℕ} (J : Finset (Finset (Edge L T)))
    (e : RealEdge L T) (he : selectedCrossings J e) :
    fixedWallVertex J (edgeEnds e).1 ∧ fixedWallVertex J (edgeEnds e).2 := by
  rcases he with ⟨W, hW, he⟩
  constructor
  · refine ⟨W, hW, Finset.mem_biUnion.mpr ⟨encodeRealEdge e, he, ?_⟩⟩
    simp [actualEnds_real]
  · refine ⟨W, hW, Finset.mem_biUnion.mpr ⟨encodeRealEdge e, he, ?_⟩⟩
    simp [actualEnds_real]

theorem selected_crossings_mixed {L T : ℕ} (J : Finset (Finset (Edge L T)))
    (σ : RawVertex → Bool) (hJ : ∀ W ∈ J, occurs actualEnds (triangles L T) σ W)
    (e : RealEdge L T) (he : selectedCrossings J e) :
    mixed edgeEnds (fun v => σ (embedVertex v)) e := by
  rcases he with ⟨W, hW, he⟩
  have hm := occurring_component_edges_mixed actualEnds (triangles L T) σ (hJ W hW)
    (encodeRealEdge e) he
  simpa only [mixed, actualEnds_real] using hm

/-- The exact incidence needed by the physical graph multi-interface norm
is derived for every actual simultaneously occurring wall family and the
manuscript's temporal boundary conditions. Auxiliary crossed edges contribute
their fixed gate endpoints to M/P even when they carry no quantum factor. -/
theorem occurring_walls_cut_incidence {n T : ℕ} (hT : 0 < T)
    (J : Finset (Finset (Edge (2 * n) T))) (σ : RawVertex → Bool)
    (hJ : ∀ W ∈ J, occurs actualEnds (triangles (2 * n) T) σ W)
    (hIn : ∀ i : Fin (2 * n), σ (embedVertex (Vertex.input (T := T) i)) = false)
    (hOut : ∀ i : Fin (2 * n), σ (embedVertex (Vertex.output (T := T) i)) = true) :
    ∀ e, selectedCrossings J e →
      retainedEndpoint hT (markedGates (fixedWallVertex J) (fun v => σ (embedVertex v)))
        (cutOrientation edgeEnds (fun v => σ (embedVertex v))) (e, false) ∧
      ¬ retainedEndpoint hT (retainedGates (fixedWallVertex J) (fun v => σ (embedVertex v)))
        (cutOrientation edgeEnds (fun v => σ (embedVertex v))) (e, true) :=
  selected_cut_incidence hT (selectedCrossings J) (fixedWallVertex J)
    (fun v => σ (embedVertex v)) hIn hOut
    (selected_crossings_mixed J σ hJ) (selected_crossings_fixed J)

theorem validGateEmbedding_injective {n T : ℕ} :
    Function.Injective (fun g : GateIndex n T =>
      embedVertex (Vertex.gate g.val.1 g.val.2)) := by
  intro g h he
  have hi := RawVertex.gate.inj he
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext hi.1
  · exact Fin.ext hi.2

/-- Shared negative gate vertices are counted once in M. Their cardinality
is at most the sum of the actual per-wall minus-gate counts, even when walls
share same-sign gate vertices. -/
theorem markedGates_card_le_sum {n T : ℕ}
    (J : Finset (Finset (Edge (2 * n) T))) (σ : RawVertex → Bool) :
    @Fintype.card {g : GateIndex n T //
      markedGates (fixedWallVertex J) (fun v => σ (embedVertex v)) g}
        (by classical exact inferInstance) ≤
      ∑ W ∈ J, (Research.BrickworkPaths.minusGateVertices σ W).card := by
  classical
  let f : {g : GateIndex n T // markedGates (fixedWallVertex J) (fun v => σ (embedVertex v)) g} →
      {v // v ∈ J.biUnion (Research.BrickworkPaths.minusGateVertices σ)} := fun g =>
    ⟨embedVertex (Vertex.gate g.val.val.1 g.val.val.2), by
      rcases g.property with ⟨⟨W, hW, hv⟩, hσ⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨W, hW, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv, hσ⟩, trivial⟩⟩
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply validGateEmbedding_injective
    exact congrArg Subtype.val he
  calc
    _ ≤ (J.biUnion (Research.BrickworkPaths.minusGateVertices σ)).card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
    _ ≤ _ := Finset.card_biUnion_le

end Research.QuantumTemporalCut
