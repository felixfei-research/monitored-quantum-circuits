import Research.QuantumSpatialRegister
import Research.QuantumSpatialResource
import Research.BrickworkSpatialCylinders
import Research.QuantumTemporalCut

/-!
# The actual spatial wall supplies the protected quantum cut

Selected real wires are the nonreference crossings of the canonical wall.
The retained boundary is the left output half, the traced boundary is its
right half and the pure auxiliary inputs. Gate prescriptions include the
physical first gates fixed through copied input endpoints.
-/

namespace Research.QuantumSpatialCut

attribute [local instance] Classical.propDecidable

open Research.BrickworkGeometry Research.BrickworkFaces Research.BrickworkFaceRealization
open Research.BrickworkCochain Research.BrickworkSpatial Research.BrickworkSpatialCylinders
open Research.BrickworkCylinders Research.QuantumGraphResource Research.QuantumSpatialResource
open Research.QuantumVertexRegister (GateIndex PortSlot portVertex endpointSlotEquiv endpointSlot_vertex)
open Research.QuantumSpatialRegister Research.TemporalCore

noncomputable def markedGates {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) (g : GateIndex n T) : Prop :=
  g ∈ spatialMinusGates θ W

noncomputable def retainedGates {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) (g : GateIndex n T) : Prop :=
  markedGates θ W g ∨ g ∉ spatialGateEndpoints W

def spatialSpin {n T : ℕ} (θ : GateIndex n T → Bool) : Vertex (2 * n) T → Bool :=
  spatialExtension θ ∘ embedVertex

noncomputable def fixedVertex {n T : ℕ} (W : Finset (Edge (2 * n) T))
    (v : Vertex (2 * n) T) : Prop := embedVertex v ∈ wallEndpoints actualEnds W

theorem marked_subset_retained {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) (g : GateIndex n T) :
    markedGates θ W g → retainedGates θ W g := Or.inl

theorem spatial_edge_not_input {n T : ℕ} (hT : 0 < T) (e : RealEdge (2 * n) T)
    (he : spatialEdge e) :
    (∀ i, embedVertex (edgeEnds e).1 ≠ RawVertex.input i) ∧
      (∀ i, embedVertex (edgeEnds e).2 ≠ RawVertex.input i) := by
  cases e with
  | inl w =>
    have ht : w.val.1.val ≠ 0 := Nat.ne_of_gt he
    constructor
    · intro i
      change embedVertex (frontier w.val.1.val w.val.2) ≠ RawVertex.input i
      rw [← rawFrontier_embeds (Nat.le_of_lt w.val.1.isLt) w.val.2]
      simp [rawFrontier, ht]
    · intro i
      simp [edgeEnds, embedVertex]
  | inr j =>
    constructor
    · intro i
      change embedVertex (frontier T j) ≠ RawVertex.input i
      rw [← rawFrontier_embeds (Nat.le_refl T) j]
      simp [rawFrontier, Nat.ne_of_gt hT]
    · intro i
      simp [edgeEnds, embedVertex]

theorem negative_fixed_slot_retained {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) (s : PortSlot n T)
    (hs : spatialSpin θ (portVertex s) = false) (hf : fixedVertex W (portVertex s))
    (hi : ∀ i, embedVertex (portVertex s) ≠ RawVertex.input i) :
    retainedSlot (markedGates θ W) s := by
  rcases s with (i | i) | ⟨g, p⟩
  · exact False.elim (hi i.val rfl)
  · change decide (n ≤ i.val) = false at hs
    have hh := of_decide_eq_false hs
    change i.val < n
    omega
  · change spatialExtension θ (gateVertex g) = false at hs
    rw [spatialExtension_at_gate] at hs
    change gateVertex g ∈ wallEndpoints actualEnds W at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hf⟩, hs⟩

theorem positive_fixed_slot_traced {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) (s : PortSlot n T)
    (hs : spatialSpin θ (portVertex s) = true) (hf : fixedVertex W (portVertex s)) :
    ¬ retainedSlot (retainedGates θ W) s := by
  rcases s with (i | i) | ⟨g, p⟩
  · exact id
  · change decide (n ≤ i.val) = true at hs
    have hh := of_decide_eq_true hs
    change ¬ i.val < n
    omega
  · change spatialExtension θ (gateVertex g) = true at hs
    rw [spatialExtension_at_gate] at hs
    change gateVertex g ∈ wallEndpoints actualEnds W at hf
    have hg : g ∈ spatialGateEndpoints W :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hf⟩
    rintro (hm | hn)
    · exact Bool.false_ne_true ((Finset.mem_filter.mp hm).2.symm.trans hs)
    · exact hn hg

theorem wall_crossing_fixed {n T : ℕ} (W : Finset (Edge (2 * n) T))
    (e : RealEdge (2 * n) T) (he : e ∈ spatialCrossings W) :
    fixedVertex W (edgeEnds e).1 ∧ fixedVertex W (edgeEnds e).2 := by
  have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  constructor
  · refine Finset.mem_biUnion.mpr ⟨encodeRealEdge e, hw, ?_⟩
    simp [actualEnds_real]
  · refine Finset.mem_biUnion.mpr ⟨encodeRealEdge e, hw, ?_⟩
    simp [actualEnds_real]

/-- The actual complete spatial component supplies every incidence premise
of the protected quantum cut on the left-output-half register. -/
theorem spatial_wall_cut_incidence {n T : ℕ} (hT : 0 < T)
    (θ : GateIndex n T → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) (spatialExtension θ) W) :
    ∀ e, e ∈ spatialCrossings W →
      retainedEndpoint hT (markedGates θ W) (spatialOrientation (spatialSpin θ)) (e, false) ∧
        ¬ retainedEndpoint hT (retainedGates θ W) (spatialOrientation (spatialSpin θ)) (e, true) := by
  intro e he
  have hsp : spatialEdge e := (Finset.mem_filter.mp he).2
  have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hmraw := occurring_component_edges_mixed actualEnds (triangles (2 * n) T)
    (spatialExtension θ) hW (encodeRealEdge e) hw
  have hm : mixed edgeEnds (spatialSpin θ) e := by
    simpa only [mixed, actualEnds_real, spatialSpin, Function.comp_apply] using hmraw
  have hor := mixed_edge_orientation edgeEnds (spatialSpin θ) e hm
  have hneg : spatialSpin θ (endpointVertex edgeEnds
      (flipEndpoint (spatialOrientation (spatialSpin θ)) (e, false))) = false := by
    simpa only [retainedRegion, flipEndpoint, spatialOrientation, if_pos hsp] using hor.1
  have hpos : spatialSpin θ (endpointVertex edgeEnds
      (flipEndpoint (spatialOrientation (spatialSpin θ)) (e, true))) = true := by
    have hn : spatialSpin θ (endpointVertex edgeEnds
        (flipEndpoint (spatialOrientation (spatialSpin θ)) (e, true))) ≠ false := by
      simpa only [retainedRegion, flipEndpoint, spatialOrientation, if_pos hsp] using hor.2
    cases hb : spatialSpin θ (endpointVertex edgeEnds
      (flipEndpoint (spatialOrientation (spatialSpin θ)) (e, true)))
    · exact False.elim (hn hb)
    · rfl
  have hfixed := Research.QuantumTemporalCut.oriented_endpoint_fixed
    (fun e => e ∈ spatialCrossings W) (fixedVertex W) (spatialOrientation (spatialSpin θ))
    (wall_crossing_fixed W) e he
  have hno := Research.QuantumTemporalCut.oriented_endpoint_fixed
    (fun e => e ∈ spatialCrossings W)
    (fun v => ∀ i, embedVertex v ≠ RawVertex.input i) (spatialOrientation (spatialSpin θ))
    (fun e he => spatial_edge_not_input hT e (Finset.mem_filter.mp he).2) e he
  constructor
  · apply negative_fixed_slot_retained θ W
    · simpa only [endpointSlot_vertex] using hneg
    · simpa only [endpointSlot_vertex] using hfixed false
    · simpa only [endpointSlot_vertex] using hno false
  · apply positive_fixed_slot_traced θ W
    · simpa only [endpointSlot_vertex] using hpos
    · simpa only [endpointSlot_vertex] using hfixed true

theorem spatialOrientation_reference_false {n T : ℕ} (θ : GateIndex n T → Bool)
    (e : RealEdge (2 * n) T) (he : ¬ spatialEdge e) :
    spatialOrientation (spatialSpin θ) e = false := by simp [spatialOrientation, he]

theorem markedGates_card {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) :
    Fintype.card {g : GateIndex n T // markedGates θ W g} = (spatialMinusGates θ W).card := by
  let e : {g : GateIndex n T // markedGates θ W g} ≃ ↥(spatialMinusGates θ W) := Equiv.refl _
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

end Research.QuantumSpatialCut
