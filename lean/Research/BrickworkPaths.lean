import Research.BrickworkLength
import Research.FanPathEncoding

/-!
# Actual anchored temporal paths and their binary presentations

The maximal-path and binary-code arguments are instantiated with the
physical fan inventory. The code is independent of the spin assignment;
the assignment is used only to derive the genuine contour path and its
no-immediate-return property.
-/

namespace Research.BrickworkPaths

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.BrickworkPathCounting
open Research.BrickworkLength Research.TemporalCore
open scoped BigOperators

theorem triangleAdjacent_symm {L T : ℕ} (σ : RawVertex → Bool) :
    Symmetric (triangleAdjacent actualEnds (triangles L T) σ) := by
  intro a b h
  rcases h with ⟨hne, ha, hb, tri, ht, hat, hbt⟩
  exact ⟨hne.symm, hb, ha, tri, ht, hbt, hat⟩

theorem component_connected_from {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (a : Edge L T) (ha : a ∈ W) :
    ∀ x ∈ W, Relation.EqvGen (triangleAdjacent actualEnds (triangles L T) σ) a x := by
  rcases hW with ⟨root, _, hr⟩
  intro x hx
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ((hr a).mp ha)) ((hr x).mp hx)

theorem component_relation_closed {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) :
    ∀ x ∈ W, ∀ y, triangleAdjacent actualEnds (triangles L T) σ x y → y ∈ W := by
  rcases hW with ⟨root, _, hr⟩
  intro x hx y hxy
  exact (hr y).mpr (Relation.EqvGen.trans _ _ _ ((hr x).mp hx) (Relation.EqvGen.rel _ _ hxy))

theorem anchored_component_inventory {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (a : RealEdge L T) (ha : encodeRealEdge a ∈ W) : W ⊆ inventory L T := by
  intro x hx
  exact (inventory_invariant σ (component_connected_from σ W hW _ ha x hx)).mp (real_mem_inventory a)

theorem component_filter_neighbors_le {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (a : Edge L T) :
    (W.filter (triangleAdjacent actualEnds (triangles L T) σ a)).card ≤ (neighbors σ a).card := by
  apply Finset.card_le_card
  intro x hx
  exact (mem_neighbors_iff σ a x).mpr (Finset.mem_filter.mp hx).2

/-- The actual component is an injective path beginning at its physical
left-boundary anchor, rather than a generic connected subset. -/
theorem actual_component_path {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (a : RealEdge L T) (ha : encodeRealEdge a ∈ W) (hla : (edgeSite a).val = 0) :
    ∃ n, ∃ p : Research.AnchoredPaths.Path
      (triangleAdjacent actualEnds (triangles L T) σ) W (encodeRealEdge a) n,
      ∀ x, x ∈ W ↔ x ∈ Set.range p.vertex := by
  exact Research.AnchoredPaths.component_path
    (triangleAdjacent actualEnds (triangles L T) σ) (triangleAdjacent_symm σ)
    W (encodeRealEdge a) ha (component_relation_closed σ W hW)
    (component_connected_from σ W hW _ ha)
    (fun x _ => (component_filter_neighbors_le σ W x).trans (neighbors_card_le_two σ x))
    ((component_filter_neighbors_le σ W (encodeRealEdge a)).trans (left_neighbors_card_le_one σ a hla))

noncomputable def lift_path_to_fans {L T n : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) (a : Edge L T)
    (p : Research.AnchoredPaths.Path (triangleAdjacent actualEnds (triangles L T) σ) W a n) :
    Research.FanPathEncoding.Path (@fanTri L T) a n := by
  classical
  have hex (i : Fin n) : ∃ f : Fan L T,
      p.vertex i.castSucc ∈ fanTri f ∧ p.vertex i.succ ∈ fanTri f := by
    rcases p.adjacent i with ⟨_, _, _, tri, ht, he, hf⟩
    rw [triangles_eq_image] at ht
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨f, he, hf⟩
  let fs : Fin n → Fan L T := fun i => Classical.choose (hex i)
  have hfs (i : Fin n) : p.vertex i.castSucc ∈ fanTri (fs i) ∧ p.vertex i.succ ∈ fanTri (fs i) :=
    Classical.choose_spec (hex i)
  refine {
    vertex := p.vertex
    fan := fs
    start := p.start
    left := fun i => (hfs i).1
    right := fun i => (hfs i).2
    step_ne := ?_
    turn := ?_ }
  · intro i he
    have hi := congrArg Fin.val (p.injective he)
    change i.val = i.val + 1 at hi
    omega
  · intro i hi he
    let j : Fin n := ⟨i, by omega⟩
    let k : Fin n := ⟨i + 1, hi⟩
    have hfaces : fs j = fs k := he
    have htri : fanTri (fs j) ∈ triangles L T := by
      rw [triangles_eq_image]
      exact Finset.mem_image.mpr ⟨fs j, Finset.mem_univ _, rfl⟩
    have hm (x : Fin (n + 1)) := occurring_component_edges_mixed actualEnds
      (triangles L T) σ hW (p.vertex x) (p.inside x)
    have hne₁ : p.vertex j.succ ≠ p.vertex j.castSucc := by
      intro h
      have hh := congrArg Fin.val (p.injective h)
      change i + 1 = i at hh
      omega
    have hne₂ : p.vertex j.succ ≠ p.vertex k.succ := by
      intro h
      have hh := congrArg Fin.val (p.injective h)
      change i + 1 = i + 1 + 1 at hh
      omega
    have hright : p.vertex k.succ ∈ fanTri (fs j) := by rw [hfaces]; exact (hfs k).2
    have hsame := mixed_triangle_partner_unique actualEnds σ (fanTri (fs j))
      (actual_triangles_genuine htri) (hfs j).2 (hfs j).1 hright
      (hm j.succ) (hm j.castSucc) (hm k.succ) hne₁ hne₂
    have hh := congrArg Fin.val (p.injective hsame)
    change i = i + 1 + 1 at hh
    omega

theorem actual_fan_path_representation {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (a : RealEdge L T) (ha : encodeRealEdge a ∈ W) (hla : (edgeSite a).val = 0) :
    ∃ n, ∃ p : Research.FanPathEncoding.Path (@fanTri L T) (encodeRealEdge a) n,
      Finset.univ.image p.vertex = W ∧ n + 1 = W.card := by
  classical
  obtain ⟨n, p, hcover⟩ := actual_component_path σ W hW a ha hla
  have hr : Finset.univ.image p.vertex = W := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using (hcover x).symm
  have hc : n + 1 = W.card := by
    rw [← hr, Finset.card_image_of_injective _ p.injective]
    simp
  exact ⟨n, lift_path_to_fans σ W hW (encodeRealEdge a) p, hr, hc⟩

abbrev LeftAnchor (L T : ℕ) := {e : RealEdge L T // (edgeSite e).val = 0}

def leftAnchorTime {L T : ℕ} (a : LeftAnchor L T) : Fin (T + 1) :=
  ⟨physicalTime a.val, by have := physicalTime_le a.val; omega⟩

theorem leftAnchorTime_injective {L T : ℕ} : Function.Injective (@leftAnchorTime L T) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have ht := congrArg Fin.val h
  apply Subtype.ext
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have htt : a.val.1 = b.val.1 := Fin.ext ht
      have hss : a.val.2 = b.val.2 := Fin.ext (ha.trans hb.symm)
      exact congrArg (fun w : Wire L T => (Sum.inl w : RealEdge L T))
        (Subtype.ext (Prod.ext htt hss))
    | inr b =>
      change a.val.1.val = T at ht
      have := a.val.1.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      change T = b.val.1.val at ht
      have := b.val.1.isLt
      omega
    | inr b => exact congrArg Sum.inr (Fin.ext (ha.trans hb.symm))

theorem leftAnchor_card_le (L T : ℕ) : Fintype.card (LeftAnchor L T) ≤ T + 1 := by
  simpa using Fintype.card_le_of_injective (@leftAnchorTime L T) leftAnchorTime_injective

noncomputable def leftAnchors (L T : ℕ) : Finset (Edge L T) := by
  classical
  exact (Finset.univ : Finset (LeftAnchor L T)).image (fun a => encodeRealEdge a.val)

theorem leftAnchors_card_le (L T : ℕ) : (leftAnchors L T).card ≤ T + 1 := by
  exact (Finset.card_image_le.trans (by simpa using leftAnchor_card_le L T))

theorem leftAnchors_degree {L T : ℕ} (e : Edge L T) (he : e ∈ leftAnchors L T) :
    (Research.FanPathEncoding.incidents fanTri e).card ≤ 1 := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  exact fanIncidents_left_card_le_one a.val a.property

theorem fanTri_card_le_three {L T : ℕ} (f : Fan L T) : (fanTri f).card ≤ 3 := by
  rw [fanTri, fanTriangle_eq]
  exact Finset.card_le_three

def TemporalWitness {L T : ℕ} (W : Finset (Edge L T)) : Prop :=
  ∃ σ : RawVertex → Bool,
    (∀ i, i < L → σ (.input i) = false) ∧
    (∀ i, i < L → σ (.output i) = true) ∧
    occurs actualEnds (triangles L T) σ W ∧
    ∃ a : RealEdge L T, encodeRealEdge a ∈ W ∧ (edgeSite a).val = 0

/-- All complete left-anchored components of the actual fixed-boundary
problem, grouped by their exact number of physical crossings. This family
includes every positive left-to-right component used in coverage. -/
noncomputable def temporalWalls (L T r : ℕ) : Finset (Finset (Edge L T)) := by
  classical
  exact (inventory L T).powerset.filter
    (fun W => (physicalCrossings W).card = r ∧ TemporalWitness W)

theorem temporal_wall_presentation {L T r : ℕ} (W : Finset (Edge L T))
    (hW : W ∈ temporalWalls L T r) :
    Nonempty (Research.FanPathEncoding.Presentation (@fanTri L T) (leftAnchors L T) (3 * r) W) := by
  classical
  have hm := Finset.mem_filter.mp hW
  have hsub : W ⊆ inventory L T := Finset.mem_powerset.mp hm.1
  rcases hm.2 with ⟨hr, σ, hbottom, htop, hocc, a, ha, hla⟩
  obtain ⟨n, p, hrange, hcard⟩ := actual_fan_path_representation σ W hocc a ha hla
  have hlen := temporal_component_length_le_three_real σ hbottom htop W hocc hsub
  have hn : n < 3 * r := by rw [hr] at hlen; omega
  have hamem : encodeRealEdge a ∈ leftAnchors L T :=
    Finset.mem_image.mpr ⟨⟨a, hla⟩, Finset.mem_univ _, rfl⟩
  exact ⟨{ anchor := ⟨encodeRealEdge a, hamem⟩
           steps := ⟨n, hn⟩
           path := p
           range_eq := hrange }⟩

/-- Exact binary enumeration bound on actual complete components. The
factor eight is derived from the proved three-to-one length estimate. -/
theorem temporal_wall_count {L T : ℕ} (r : ℕ) :
    (temporalWalls L T r).card ≤ (leftAnchors L T).card * (8 ^ r - 1) := by
  have h := Research.FanPathEncoding.family_card_le (@fanTri L T) fanTri_card_le_three
    (fun e => fanIncidents_card_le_two e) (leftAnchors L T) leftAnchors_degree
    (temporalWalls L T r) (3 * r) (temporal_wall_presentation)
  have hp : (2 : ℕ) ^ (3 * r) = 8 ^ r := by rw [pow_mul]; norm_num
  simpa only [hp] using h

theorem temporal_wall_count_horizon {L T : ℕ} (r : ℕ) :
    (temporalWalls L T r).card ≤ (T + 1) * (8 ^ r - 1) :=
  (temporal_wall_count r).trans (Nat.mul_le_mul_right _ (leftAnchors_card_le L T))

/-- The manuscript's `16 M_T 8^r` estimate follows with the actual number
of left-boundary real bonds as M_T. The proved estimate is stronger. -/
theorem temporal_wall_count_manuscript {L T : ℕ} (hL : 0 < L) (r : ℕ) :
    (temporalWalls L T r).card < 16 * (leftAnchors L T).card * 8 ^ r := by
  classical
  let a : LeftAnchor L T := ⟨.inr ⟨0, hL⟩, rfl⟩
  have hA : 0 < (leftAnchors L T).card := Finset.card_pos.mpr
    ⟨encodeRealEdge a.val, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  have hp : 0 < (8 : ℕ) ^ r := pow_pos (by decide) r
  calc
    _ ≤ (leftAnchors L T).card * (8 ^ r - 1) := temporal_wall_count r
    _ < (leftAnchors L T).card * 8 ^ r := Nat.mul_lt_mul_of_pos_left (by omega) hA
    _ ≤ 16 * (leftAnchors L T).card * 8 ^ r := by
      have h := Nat.mul_le_mul_right (leftAnchors L T).card (by decide : 1 ≤ 16)
      simpa only [one_mul] using Nat.mul_le_mul_right (8 ^ r) h

theorem temporal_wall_count_horizon_manuscript {L T : ℕ} (r : ℕ) :
    (temporalWalls L T r).card < 16 * (T + 1) * 8 ^ r := by
  have hp : 0 < (8 : ℕ) ^ r := pow_pos (by decide) r
  calc
    _ ≤ (T + 1) * (8 ^ r - 1) := temporal_wall_count_horizon r
    _ < (T + 1) * 8 ^ r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ ≤ 16 * (T + 1) * 8 ^ r := by
      have h := Nat.mul_le_mul_right (T + 1) (by decide : 1 ≤ 16)
      simpa only [one_mul] using Nat.mul_le_mul_right (8 ^ r) h

noncomputable def minusEndpoints {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) : Finset RawVertex :=
  (wallEndpoints actualEnds W).filter (fun v => σ v = false)

noncomputable def minusGateVertices {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) : Finset RawVertex :=
  (minusEndpoints σ W).filter (fun v => match v with | .gate _ _ => True | _ => False)

def minusEndpoint {L T : ℕ} (σ : RawVertex → Bool) (e : Edge L T) : RawVertex :=
  if σ (actualEnds e).1 = false then (actualEnds e).1 else (actualEnds e).2

theorem negative_incident_eq_minusEndpoint {L T : ℕ} (σ : RawVertex → Bool)
    (e : Edge L T) (hm : mixed actualEnds σ e) (v : RawVertex)
    (hv : incident actualEnds e v) (hs : σ v = false) : v = minusEndpoint σ e := by
  rcases hv with rfl | rfl
  · simp [minusEndpoint, hs]
  · by_cases h : σ (actualEnds e).1 = false
    · exact False.elim (hm (h.trans hs.symm))
    · simp [minusEndpoint, h]

/-- Each mixed edge has only one negative endpoint, so the set of fixed
negative gate vertices costs at most one factor per triangulated crossing. -/
theorem minusEndpoints_card_le {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) :
    (minusEndpoints σ W).card ≤ W.card := by
  classical
  have hs : minusEndpoints σ W ⊆ W.image (minusEndpoint σ) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvW, hvminus⟩
    obtain ⟨e, heW, hve⟩ := Finset.mem_biUnion.mp hvW
    have hincident : incident actualEnds e v := by
      simpa only [incident, Finset.mem_insert, Finset.mem_singleton] using hve
    refine Finset.mem_image.mpr ⟨e, heW, ?_⟩
    exact (negative_incident_eq_minusEndpoint σ e
      (occurring_component_edges_mixed actualEnds (triangles L T) σ hW e heW)
      v hincident hvminus).symm
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem minusGateVertices_card_le {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) :
    (minusGateVertices σ W).card ≤ W.card :=
  (Finset.card_filter_le _ _).trans (minusEndpoints_card_le σ W hW)

theorem minusGateVertices_card_le_three_real {L T : ℕ} (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) :
    (minusGateVertices σ W).card ≤ 3 * (physicalCrossings W).card :=
  (minusGateVertices_card_le σ W hW).trans
    (temporal_component_length_le_three_real σ hbottom htop W hW hsub)

end Research.BrickworkPaths
