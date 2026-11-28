import Research.BrickworkSpatial
import Research.BrickworkCylinders

/-!
# Exact spatial wall cylinders on the physical matching gates

The rank-one reference completion carries the spin of its adjacent first
matching gate. Every physical gate assignment has one complete component
through the fixed half-chain anchor. Its orientation is fixed by the output
boundary, so the resulting canonical finite gate cylinders are disjoint
and partition the entire physical spin expansion.
-/

namespace Research.BrickworkSpatialCylinders

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.BrickworkPathCounting
open Research.BrickworkLength Research.BrickworkPaths Research.BrickworkCochain
open Research.BrickworkSpatial Research.BrickworkCylinders Research.QuantumVertexRegister
open Research.TemporalCore Research.ContourStokes
open scoped BigOperators

/-- The original gate spin assignment, with the half-chain output boundary
and input-reference stubs deterministically copied from their first gate. -/
def spatialExtension {n T : ℕ} (θ : GateIndex n T → Bool) : RawVertex → Bool
  | .input i => gateExtension θ (.gate 0 (gateLeft 0 i))
  | .gate t j => gateExtension θ (.gate t j)
  | .output i => decide (n ≤ i)

theorem spatialExtension_at_gate {n T : ℕ} (θ : GateIndex n T → Bool) (g : GateIndex n T) :
    spatialExtension θ (gateVertex g) = θ g := gateExtension_at_gate θ g

theorem spatialExtension_reference_unmixed {n T : ℕ} (θ : GateIndex n T → Bool) :
    ReferenceUnmixed (n := n) (spatialExtension θ) := fun _ _ => rfl

def InputBound (L : ℕ) : RawVertex → Prop
  | .input i => i < L
  | _ => True

theorem rawFrontier_input_bound {L t i : ℕ} (hi : i < L) :
    InputBound L (rawFrontier L t i) := by
  unfold rawFrontier
  split_ifs <;> simp_all [InputBound]

theorem face_vertices_input_bound {L T : ℕ} (f : Face L T) :
    ∀ v ∈ vertices f, InputBound L v := by
  rcases f with ⟨⟨q, t, j⟩, hf⟩
  fin_cases q <;> simp [admissible] at hf <;> simp [vertices, InputBound] <;> omega

theorem vertexAt_input_bound {L T : ℕ} (f : Face L T) (k : ℕ) :
    InputBound L (vertexAt f k) := by
  unfold vertexAt
  by_cases hk : k < (vertices f).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact face_vertices_input_bound f _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    have hL : 4 ≤ L := f.property.1
    change 0 < L
    omega

theorem actualEnds_input_bound {L T : ℕ} (e : Edge L T) (he : Valid e) :
    InputBound L (actualEnds e).1 ∧ InputBound L (actualEnds e).2 := by
  cases e with
  | diagonal f k => exact ⟨vertexAt_input_bound f 0, vertexAt_input_bound f k⟩
  | original b =>
    cases b with
    | arrival t i => exact ⟨rawFrontier_input_bound he.2.1, trivial⟩
    | terminal i => exact ⟨rawFrontier_input_bound he, trivial⟩
    | bottom i => exact ⟨by change i < L; have hi : i + 1 < L := he; omega, he⟩
    | top i => exact ⟨trivial, trivial⟩

theorem wall_input_bound {L T : ℕ} (W : Finset (Edge L T))
    (hsub : W ⊆ inventory L T) (i : ℕ) (hi : RawVertex.input i ∈ wallEndpoints actualEnds W) : i < L := by
  obtain ⟨e, he, hi⟩ := Finset.mem_biUnion.mp hi
  have hb := actualEnds_input_bound e (inventory_valid (hsub he))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with hi | hi
  · have h := hb.1
    rw [← hi] at h
    exact h
  · have h := hb.2
    rw [← hi] at h
    exact h

/-- Physical gates fixed by the component endpoints. Input-stub endpoints
refer to their adjacent first matching gate, rather than independent spins. -/
noncomputable def spatialGateEndpoints {n T : ℕ} (W : Finset (Edge (2 * n) T)) :
    Finset (GateIndex n T) :=
  Finset.univ.filter (fun g => gateVertex g ∈ wallEndpoints actualEnds W ∨
    ∃ i, i < 2 * n ∧ RawVertex.input i ∈ wallEndpoints actualEnds W ∧
      gateVertex g = .gate 0 (gateLeft 0 i))

theorem agreesOnWall_iff_spatial_gate_endpoints {n T : ℕ} (hT : 0 < T)
    (θ₀ θ : GateIndex n T → Bool) (W : Finset (Edge (2 * n) T))
    (hsub : W ⊆ inventory (2 * n) T) :
    agreesOnWall actualEnds W (spatialExtension θ₀) (spatialExtension θ) ↔
      ∀ g ∈ spatialGateEndpoints W, θ g = θ₀ g := by
  rw [agreesOnWall_iff_endpoints]
  constructor
  · intro h g hg
    rcases (Finset.mem_filter.mp hg).2 with hg | ⟨i, _, hi, hgi⟩
    · simpa only [spatialExtension_at_gate] using h (gateVertex g) hg
    · have he := h (.input i) hi
      change gateExtension θ (.gate 0 (gateLeft 0 i)) = gateExtension θ₀ (.gate 0 (gateLeft 0 i)) at he
      rw [← hgi, gateExtension_at_gate, gateExtension_at_gate] at he
      exact he
  · intro h v hv
    cases v with
    | output i => rfl
    | gate t j =>
      obtain ⟨g, hg⟩ := realized_gate_exists (wallEndpoints_gate_realized W hsub hv)
      have hmem : g ∈ spatialGateEndpoints W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rw [hg]; exact hv)⟩
      have he := h g hmem
      simpa only [← spatialExtension_at_gate θ g, ← spatialExtension_at_gate θ₀ g, hg] using he
    | input i =>
      have hi := wall_input_bound W hsub i hv
      have hr := active_gate_realized hT (⟨i, hi⟩ : Fin (2 * n)) (Or.inl rfl)
      obtain ⟨g, hg⟩ := realized_gate_exists hr
      have hmem : g ∈ spatialGateEndpoints W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, hi, hv, hg⟩⟩
      have he := h g hmem
      change gateExtension θ (.gate 0 (gateLeft 0 i)) = gateExtension θ₀ (.gate 0 (gateLeft 0 i))
      rw [← hg, gateExtension_at_gate, gateExtension_at_gate]
      exact he


def SpatialOccurs {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) : Prop :=
  occurs actualEnds (triangles (2 * n) T) (spatialExtension θ) W ∧ spatialAnchor n T ∈ W

/-- The actual anchored family on the original finite gate-spin inventory. -/
noncomputable def anchoredWalls (n T : ℕ) : Finset (Finset (Edge (2 * n) T)) :=
  (inventory (2 * n) T).powerset.filter
    (fun W => ∃ θ : GateIndex n T → Bool, SpatialOccurs θ W)

noncomputable def canonicalSpatialSpin (n T : ℕ) (W : Finset (Edge (2 * n) T)) :
    GateIndex n T → Bool :=
  if h : ∃ θ : GateIndex n T → Bool, SpatialOccurs θ W then Classical.choose h
  else fun _ => false

theorem anchoredWalls_subset_inventory {n T : ℕ} {W : Finset (Edge (2 * n) T)}
    (hW : W ∈ anchoredWalls n T) : W ⊆ inventory (2 * n) T :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1

theorem canonicalSpatialSpin_spec {n T : ℕ} {W : Finset (Edge (2 * n) T)}
    (hW : W ∈ anchoredWalls n T) : SpatialOccurs (canonicalSpatialSpin n T W) W := by
  have h := (Finset.mem_filter.mp hW).2
  simpa only [canonicalSpatialSpin, dif_pos h] using Classical.choose_spec h

noncomputable def spatialCylinder {n T : ℕ} (W : Finset (Edge (2 * n) T)) :
    Finset (GateIndex n T → Bool) :=
  spinCylinder (spatialGateEndpoints W) (canonicalSpatialSpin n T W)

/-- The fixed output anchor determines every endpoint sign of the complete
component. Its occurrence event is exactly the finite physical gate cylinder. -/
theorem spatial_occurs_iff_mem_cylinder {n T : ℕ} (hT : 0 < T)
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ anchoredWalls n T)
    (θ : GateIndex n T → Bool) : SpatialOccurs θ W ↔ θ ∈ spatialCylinder W := by
  have hc := canonicalSpatialSpin_spec hW
  have heq := agreesOnWall_iff_spatial_gate_endpoints hT (canonicalSpatialSpin n T W) θ W
    (anchoredWalls_subset_inventory hW)
  change SpatialOccurs θ W ↔ θ ∈ spinCylinder (spatialGateEndpoints W) (canonicalSpatialSpin n T W)
  simp only [spinCylinder, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hθ
    apply heq.mp
    exact component_orientation_determines_endpoint_spins actualEnds (triangles (2 * n) T)
      (fun _ ht => actual_triangles_genuine ht) _ _ W hc.1 hθ.1
      (spatialAnchor n T) hc.2 (.output (n - 1)) (Or.inl rfl) rfl
  · intro hθ
    exact ⟨occurs_stable_under_free_spins actualEnds (triangles (2 * n) T)
      (fun _ ht => actual_triangles_genuine ht) _ _ W hc.1 (heq.mpr hθ), hc.2⟩

/-- Exact spatial coverage of every physical gate-spin assignment. -/
theorem spatial_gate_cylinders_cover {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) :
    (anchoredWalls n T).biUnion spatialCylinder = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro θ
  obtain ⟨W, hocc, ha⟩ := spatial_anchor_component_exists hn hT (spatialExtension θ) (fun _ _ => rfl)
  have hsub := spatial_component_subset_inventory hn hT (spatialExtension θ) W hocc ha
  have hW : W ∈ anchoredWalls n T :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, θ, hocc, ha⟩
  exact Finset.mem_biUnion.mpr
    ⟨W, hW, (spatial_occurs_iff_mem_cylinder (by omega) hW θ).mp ⟨hocc, ha⟩⟩

/-- Distinct anchored components cannot occur in one assignment: each
would contain the same fixed mixed boundary edge. Hence the cylinders
form a disjoint partition rather than only a covering. -/
theorem spatial_gate_cylinders_disjoint {n T : ℕ} (hT : 0 < T) :
    Set.PairwiseDisjoint (↑(anchoredWalls n T) : Set (Finset (Edge (2 * n) T))) spatialCylinder := by
  intro W hW Z hZ hne
  apply Finset.disjoint_left.mpr
  intro θ hθW hθZ
  have hw := (spatial_occurs_iff_mem_cylinder hT hW θ).mpr hθW
  have hz := (spatial_occurs_iff_mem_cylinder hT hZ θ).mpr hθZ
  have hd := occurring_components_disjoint actualEnds (triangles (2 * n) T)
    (spatialExtension θ) hw.1 hz.1 hne
  exact Finset.disjoint_left.mp hd hw.2 hz.2

/-- Complete physical spin expansion as a disjoint sum over one actual
anchored wall. No residual spin term or orientation assumption remains. -/
theorem full_spatial_gate_spin_sum {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {Y : Type*} [AddCommMonoid Y] (X : (GateIndex n T → Bool) → Y) :
    (∑ θ, X θ) = ∑ W ∈ anchoredWalls n T, ∑ θ ∈ spatialCylinder W, X θ := by
  rw [← Finset.sum_biUnion (spatial_gate_cylinders_disjoint (by omega : 0 < T)),
    spatial_gate_cylinders_cover hn hT]

/-- Exact local-map recombination for the entire spatial expansion. Only
the physical gates incident to the canonical wall stay fixed; every other
local factor becomes the sum of its two spin-labelled maps. -/
theorem full_spatial_multilinear_recombination {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {K Y : Type*} [Semiring K] {X : GateIndex n T → Type*}
    [∀ g, AddCommMonoid (X g)] [∀ g, Module K (X g)]
    [AddCommMonoid Y] [Module K Y]
    (F : MultilinearMap K X Y) (localMap : ∀ g, Bool → X g) :
    (∑ θ : GateIndex n T → Bool, F (fun g => localMap g (θ g))) =
      ∑ W ∈ anchoredWalls n T,
        F (fun g => if g ∈ spatialGateEndpoints W then
          localMap g (canonicalSpatialSpin n T W g)
          else localMap g false + localMap g true) := by
  rw [full_spatial_gate_spin_sum hn hT]
  apply Finset.sum_congr rfl
  intro W _
  exact cylinder_multilinear_recombination F localMap (spatialGateEndpoints W)
    (canonicalSpatialSpin n T W)

theorem anchoredWalls_mem_spatialWalls {n T : ℕ} {W : Finset (Edge (2 * n) T)}
    (hW : W ∈ anchoredWalls n T) : W ∈ spatialWalls n T (spatialCrossings W).card := by
  have hc := canonicalSpatialSpin_spec hW
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (anchoredWalls_subset_inventory hW),
    rfl, spatialExtension (canonicalSpatialSpin n T W), (fun _ _ => rfl),
    spatialExtension_reference_unmixed _, hc⟩

theorem anchoredWalls_capacity {n T : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ anchoredWalls n T) :
    n ≤ (spatialCrossings W).card :=
  spatial_wall_capacity hn hT (anchoredWalls_mem_spatialWalls hW)

theorem anchoredWalls_minusGateVertices_le {n T : ℕ}
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ anchoredWalls n T) :
    (minusGateVertices (spatialExtension (canonicalSpatialSpin n T W)) W).card ≤
      3 * (spatialCrossings W).card + 4 := by
  have hc := canonicalSpatialSpin_spec hW
  exact spatial_component_minus_gates _ W hc.1 (anchoredWalls_subset_inventory hW)
    (spatialExtension_reference_unmixed _) hc.2

theorem anchoredWalls_count {n T : ℕ} (r : ℕ) :
    ((anchoredWalls n T).filter (fun W => (spatialCrossings W).card = r)).card < 16 * 8 ^ r := by
  apply lt_of_le_of_lt (Finset.card_le_card ?_) (spatial_wall_count r)
  intro W hW
  have hm := Finset.mem_filter.mp hW
  simpa only [hm.2] using anchoredWalls_mem_spatialWalls hm.1


theorem gateVertex_injective {n T : ℕ} : Function.Injective (@gateVertex n T) := by
  intro g h he
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    exact (RawVertex.gate.inj he).1
  · apply Fin.ext
    exact (RawVertex.gate.inj he).2

/-- A raw completion vertex has at most one associated physical gate. -/
def gateAttachment {n T : ℕ} (g : GateIndex n T) (v : RawVertex) : Prop :=
  v = gateVertex g ∨ ∃ i, i < 2 * n ∧ v = .input i ∧
    gateVertex g = .gate 0 (gateLeft 0 i)

theorem gateAttachment_unique {n T : ℕ} {g h : GateIndex n T} {v : RawVertex}
    (hg : gateAttachment g v) (hh : gateAttachment h v) : g = h := by
  rcases hg with hg | ⟨i, _, hvi, hgi⟩
  · rcases hh with hh | ⟨j, _, hvj, _⟩
    · exact gateVertex_injective (hg.symm.trans hh)
    · have he := hg.symm.trans hvj
      cases he
  · rcases hh with hh | ⟨j, _, hvj, hhj⟩
    · have he := hh.symm.trans hvi
      cases he
    · have hij : i = j := RawVertex.input.inj (hvi.symm.trans hvj)
      subst j
      exact gateVertex_injective (hgi.trans hhj.symm)

theorem gateAttachment_spin {n T : ℕ} (θ : GateIndex n T → Bool)
    {g : GateIndex n T} {v : RawVertex} (hv : gateAttachment g v) :
    spatialExtension θ v = θ g := by
  rcases hv with rfl | ⟨i, _, rfl, hgi⟩
  · exact spatialExtension_at_gate θ g
  · change gateExtension θ (.gate 0 (gateLeft 0 i)) = θ g
    rw [← hgi, gateExtension_at_gate]

theorem spatialGateEndpoints_attachment {n T : ℕ} (W : Finset (Edge (2 * n) T))
    {g : GateIndex n T} (hg : g ∈ spatialGateEndpoints W) :
    ∃ v ∈ wallEndpoints actualEnds W, gateAttachment g v := by
  rcases (Finset.mem_filter.mp hg).2 with hg | ⟨i, hi, hvi, hgi⟩
  · exact ⟨gateVertex g, hg, Or.inl rfl⟩
  · exact ⟨.input i, hvi, Or.inr ⟨i, hi, rfl, hgi⟩⟩

noncomputable def spatialMinusGates {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) : Finset (GateIndex n T) :=
  (spatialGateEndpoints W).filter (fun g => θ g = false)

/-- Counting the actual prescribed physical minus gates, including gates
fixed through copied input stubs. Their unique associated negative endpoints
inject into the negative endpoint inventory of the actual wall. -/
theorem spatialMinusGates_card_le {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) (spatialExtension θ) W) :
    (spatialMinusGates θ W).card ≤ W.card := by
  have hex (g : spatialMinusGates θ W) :
      ∃ v : minusEndpoints (spatialExtension θ) W, gateAttachment g.val v.val := by
    have hm := Finset.mem_filter.mp g.property
    obtain ⟨v, hv, hvg⟩ := spatialGateEndpoints_attachment W hm.1
    exact ⟨⟨v, Finset.mem_filter.mpr ⟨hv, (gateAttachment_spin θ hvg).trans hm.2⟩⟩, hvg⟩
  let enc (g : spatialMinusGates θ W) : minusEndpoints (spatialExtension θ) W :=
    Classical.choose (hex g)
  have henc (g : spatialMinusGates θ W) : gateAttachment g.val (enc g).val :=
    Classical.choose_spec (hex g)
  have hc : (spatialMinusGates θ W).card ≤ (minusEndpoints (spatialExtension θ) W).card := by
    apply Finset.card_le_card_of_injective (f := enc)
    intro g h he
    apply Subtype.ext
    exact gateAttachment_unique (henc g) (by rw [he]; exact henc h)
  exact hc.trans (minusEndpoints_card_le (spatialExtension θ) W hW)

theorem anchoredWalls_spatialMinusGates_le {n T : ℕ}
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ anchoredWalls n T) :
    (spatialMinusGates (canonicalSpatialSpin n T W) W).card ≤
      3 * (spatialCrossings W).card + 4 := by
  have hc := canonicalSpatialSpin_spec hW
  exact (spatialMinusGates_card_le _ W hc.1).trans
    (spatial_component_length _ W hc.1 (anchoredWalls_subset_inventory hW)
      (spatialExtension_reference_unmixed _) hc.2)

end Research.BrickworkSpatialCylinders
