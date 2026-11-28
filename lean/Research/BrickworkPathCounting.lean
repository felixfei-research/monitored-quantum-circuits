import Research.BrickworkCoverage

/-!
# Concrete incidence bounds for temporal contour paths

These bounds are derived from the all-size physical face inventory. An
original real wire has at most two incident original faces and belongs to
exactly one fan triangle in each such face. Boundary wires have at most
one incident face. The next counting step can therefore use the actual
binary continuation structure rather than an assumed bounded-degree graph.
-/

namespace Research.BrickworkPathCounting

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.TemporalCore
open scoped BigOperators

noncomputable def faceIncidents {L T : ℕ} (e : Edge L T) : Finset (Face L T) := by
  classical
  exact Finset.univ.filter (fun f => e ∈ boundary f)

noncomputable def fanIncidents {L T : ℕ} (e : Edge L T) : Finset (Fan L T) := by
  classical
  exact Finset.univ.filter (fun f => e ∈ fanTri f)

theorem face_gap_injective_on_real {L T : ℕ} (e : RealEdge L T) :
    Set.InjOn gap (↑(faceIncidents (encodeRealEdge e)) : Set (Face L T)) := by
  intro f hf g hg hgap
  have hfm := (physical_mem_boundary_iff f e).mp (Finset.mem_filter.mp hf).2
  have hgm := (physical_mem_boundary_iff g e).mp (Finset.mem_filter.mp hg).2
  apply faceKey_injective
  exact Prod.ext hgap (by change level f = level g; rw [hfm.2, hgm.2, hgap])

/-- Every physical wire has at most the two neighboring site-gap faces. -/
theorem faceIncidents_real_card_le_two {L T : ℕ} (e : RealEdge L T) :
    (faceIncidents (encodeRealEdge e)).card ≤ 2 := by
  classical
  have hm : Set.MapsTo gap (↑(faceIncidents (encodeRealEdge e)) : Set (Face L T))
      (↑({(edgeSite e).val, (edgeSite e).val - 1} : Finset ℕ) : Set ℕ) := by
    intro f hf
    have h := (physical_mem_boundary_iff f e).mp (Finset.mem_filter.mp hf).2
    change gap f ∈ ({(edgeSite e).val, (edgeSite e).val - 1} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card_of_injOn gap hm (face_gap_injective_on_real e)).trans
    Finset.card_le_two

theorem faceIncidents_left_card_le_one {L T : ℕ} (e : RealEdge L T)
    (he : (edgeSite e).val = 0) : (faceIncidents (encodeRealEdge e)).card ≤ 1 := by
  classical
  have hm : Set.MapsTo gap (↑(faceIncidents (encodeRealEdge e)) : Set (Face L T))
      (↑({0} : Finset ℕ) : Set ℕ) := by
    intro f hf
    have h := (physical_mem_boundary_iff f e).mp (Finset.mem_filter.mp hf).2
    change gap f ∈ ({0} : Finset ℕ)
    simp only [Finset.mem_singleton]
    omega
  simpa using Finset.card_le_card_of_injOn gap hm (face_gap_injective_on_real e)

theorem faceIncidents_right_card_le_one {L T : ℕ} (e : RealEdge L T)
    (he : (edgeSite e).val = L - 1) : (faceIncidents (encodeRealEdge e)).card ≤ 1 := by
  classical
  have hm : Set.MapsTo gap (↑(faceIncidents (encodeRealEdge e)) : Set (Face L T))
      (↑({L - 2} : Finset ℕ) : Set ℕ) := by
    intro f hf
    have h := (physical_mem_boundary_iff f e).mp (Finset.mem_filter.mp hf).2
    have hb := (faceKey_bounds f).1
    change gap f + 1 < L at hb
    change gap f ∈ ({L - 2} : Finset ℕ)
    simp only [Finset.mem_singleton]
    omega
  simpa using Finset.card_le_card_of_injOn gap hm (face_gap_injective_on_real e)

theorem original_mem_fan_iff {L T : ℕ} (f : Face L T) (k : ℕ) (b : Bond) :
    Edge.original b ∈ fanTriangle f k ↔
      (k = 0 ∧ Edge.original b = boundaryAt f 0) ∨
      Edge.original b = boundaryAt f (k + 1) ∨
      (k + 3 = (boundary f).length ∧
        Edge.original b = boundaryAt f ((boundary f).length - 1)) := by
  classical
  by_cases hk : k = 0
  · subst k
    by_cases hn : 3 = (boundary f).length <;> simp [fanTriangle, hn]
  · by_cases hn : k + 3 = (boundary f).length <;> simp [fanTriangle, hk, hn]

theorem original_fan_mem_boundary {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k + 2 < (boundary f).length) (b : Bond)
    (he : Edge.original b ∈ fanTriangle f k) : Edge.original b ∈ boundary f := by
  have hl := (boundary_length f).1
  rcases (original_mem_fan_iff f k b).mp he with ⟨_, h⟩ | h | ⟨_, h⟩
  · rw [h]
    exact boundaryAt_mem f 0 (by omega)
  · rw [h]
    exact boundaryAt_mem f (k + 1) (by omega)
  · rw [h]
    exact boundaryAt_mem f _ (by omega)

theorem boundary_index_eq_of_eq {L T : ℕ} (f : Face L T) {a b : ℕ}
    (he : boundaryAt f a = boundaryAt f b)
    (ha : a < (boundary f).length) (hb : b < (boundary f).length) : a = b :=
  (boundaryAt_inj f ha hb).mp he

/-- Each original polygon side belongs to just one triangle of its fan. -/
theorem original_fan_index_unique {L T k k' : ℕ} (f : Face L T) (b : Bond)
    (hk : k + 2 < (boundary f).length) (hk' : k' + 2 < (boundary f).length)
    (he : Edge.original b ∈ fanTriangle f k) (he' : Edge.original b ∈ fanTriangle f k') :
    k = k' := by
  have hl := (boundary_length f).1
  rcases (original_mem_fan_iff f k b).mp he with ⟨hka, he⟩ | he | ⟨hka, he⟩
  <;> rcases (original_mem_fan_iff f k' b).mp he' with ⟨hkb, he'⟩ | he' | ⟨hkb, he'⟩
  all_goals
    have hidx := boundary_index_eq_of_eq f (he.symm.trans he') (by omega) (by omega)
    omega

theorem original_fan_faces_injective {L T : ℕ} (b : Bond) :
    Set.InjOn (fun f : Fan L T => f.1)
      (↑(fanIncidents (.original b : Edge L T)) : Set (Fan L T)) := by
  rintro ⟨f, ⟨k, hk⟩⟩ ha ⟨g, ⟨k', hk'⟩⟩ hb hfg
  dsimp at hfg
  subst g
  have he : Edge.original b ∈ fanTriangle f k.val := (Finset.mem_filter.mp ha).2
  have he' : Edge.original b ∈ fanTriangle f k'.val := (Finset.mem_filter.mp hb).2
  have hkk : k = k' := Fin.ext (original_fan_index_unique f b hk hk' he he')
  subst k'
  rfl

theorem fanIncidents_original_card_le {L T : ℕ} (b : Bond) :
    (fanIncidents (.original b : Edge L T)).card ≤
      (faceIncidents (.original b : Edge L T)).card := by
  apply Finset.card_le_card_of_injOn (fun f : Fan L T => f.1)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      original_fan_mem_boundary f.1 f.2.val.val f.2.property b (Finset.mem_filter.mp hf).2⟩
  · exact original_fan_faces_injective b

theorem fanIncidents_real_card_le_two {L T : ℕ} (e : RealEdge L T) :
    (fanIncidents (encodeRealEdge e)).card ≤ 2 := by
  have h : (fanIncidents (encodeRealEdge e)).card ≤ (faceIncidents (encodeRealEdge e)).card := by
    cases e <;> exact fanIncidents_original_card_le _
  exact h.trans (faceIncidents_real_card_le_two e)

theorem fanIncidents_left_card_le_one {L T : ℕ} (e : RealEdge L T)
    (he : (edgeSite e).val = 0) : (fanIncidents (encodeRealEdge e)).card ≤ 1 := by
  have h : (fanIncidents (encodeRealEdge e)).card ≤ (faceIncidents (encodeRealEdge e)).card := by
    cases e <;> exact fanIncidents_original_card_le _
  exact h.trans (faceIncidents_left_card_le_one e he)

theorem fanIncidents_right_card_le_one {L T : ℕ} (e : RealEdge L T)
    (he : (edgeSite e).val = L - 1) : (fanIncidents (encodeRealEdge e)).card ≤ 1 := by
  have h : (fanIncidents (encodeRealEdge e)).card ≤ (faceIncidents (encodeRealEdge e)).card := by
    cases e <;> exact fanIncidents_original_card_le _
  exact h.trans (faceIncidents_right_card_le_one e he)

theorem faceIncidents_bottom_card_le_one {L T : ℕ} (i : ℕ) :
    (faceIncidents (.original (.bottom i) : Edge L T)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro f hf g hg
  have hfm := (bottom_mem_boundary_iff f).mp (Finset.mem_filter.mp hf).2
  have hgm := (bottom_mem_boundary_iff g).mp (Finset.mem_filter.mp hg).2
  apply faceKey_injective
  simp [faceKey, hfm, hgm]

theorem faceIncidents_top_card_le_one {L T : ℕ} (i : ℕ) :
    (faceIncidents (.original (.top i) : Edge L T)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro f hf g hg
  have hfm := (top_mem_boundary_iff f).mp (Finset.mem_filter.mp hf).2
  have hgm := (top_mem_boundary_iff g).mp (Finset.mem_filter.mp hg).2
  apply faceKey_injective
  simp [faceKey, hfm, hgm]

theorem faceIncidents_invalid_empty {L T : ℕ} (e : Edge L T) (he : ¬ Valid e) :
    faceIncidents e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  exact he (boundary_valid f e (Finset.mem_filter.mp hf).2)

theorem faceIncidents_original_card_le_two {L T : ℕ} (b : Bond) :
    (faceIncidents (.original b : Edge L T)).card ≤ 2 := by
  cases b with
  | arrival t i =>
    by_cases hv : Valid (.original (.arrival t i) : Edge L T)
    · obtain ⟨w, he, _⟩ := real_valid_decodes hv
        (show realSite (.original (.arrival t i) : Edge L T) = some i from rfl)
      simpa only [he] using faceIncidents_real_card_le_two w
    · simp [faceIncidents_invalid_empty _ hv]
  | terminal i =>
    by_cases hv : Valid (.original (.terminal i) : Edge L T)
    · obtain ⟨w, he, _⟩ := real_valid_decodes hv
        (show realSite (.original (.terminal i) : Edge L T) = some i from rfl)
      simpa only [he] using faceIncidents_real_card_le_two w
    · simp [faceIncidents_invalid_empty _ hv]
  | bottom i => exact (faceIncidents_bottom_card_le_one i).trans (by decide)
  | top i => exact (faceIncidents_top_card_le_one i).trans (by decide)

theorem diagonal_not_mem_boundary {L T : ℕ} (f g : Face L T) (m : ℕ) :
    Edge.diagonal g m ∉ boundary f := by
  rcases f with ⟨⟨q, t, j⟩, hf⟩
  fin_cases q <;> simp [boundary]

theorem diagonal_ne_boundaryAt {L T : ℕ} (f g : Face L T) (m k : ℕ)
    (hk : k < (boundary f).length) : Edge.diagonal g m ≠ boundaryAt f k := by
  intro he
  apply diagonal_not_mem_boundary f g m
  rw [he]
  exact boundaryAt_mem f k hk

/-- The only triangles incident on a diagonal are its two neighboring
triangles in its own original face. -/
theorem diagonal_mem_fan_iff {L T : ℕ} (f g : Face L T) (m k : ℕ)
    (hk : k + 2 < (boundary f).length) :
    Edge.diagonal g m ∈ fanTriangle f k ↔ g = f ∧
      ((k ≠ 0 ∧ m = k + 1) ∨ (k + 3 ≠ (boundary f).length ∧ m = k + 2)) := by
  classical
  have h0 := diagonal_ne_boundaryAt f g m 0 (by omega)
  have hmid := diagonal_ne_boundaryAt f g m (k + 1) (by omega)
  have hlast := diagonal_ne_boundaryAt f g m ((boundary f).length - 1) (by omega)
  simp only [fanTriangle, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all [Edge.diagonal.injEq, or_and_left]
  all_goals tauto

theorem diagonal_fan_index_injective {L T : ℕ} (g : Face L T) (m : ℕ) :
    Set.InjOn (fun f : Fan L T => f.2.val.val)
      (↑(fanIncidents (.diagonal g m)) : Set (Fan L T)) := by
  rintro ⟨f, ⟨k, hk⟩⟩ hf ⟨f', ⟨k', hk'⟩⟩ hf' he
  have hg := (diagonal_mem_fan_iff f g m k.val hk).mp (Finset.mem_filter.mp hf).2
  have hg' := (diagonal_mem_fan_iff f' g m k'.val hk').mp (Finset.mem_filter.mp hf').2
  have hff : f = f' := hg.1.symm.trans hg'.1
  subst f'
  have hkk : k = k' := Fin.ext he
  subst k'
  rfl

theorem fanIncidents_diagonal_card_le_two {L T : ℕ} (g : Face L T) (m : ℕ) :
    (fanIncidents (.diagonal g m)).card ≤ 2 := by
  classical
  have hm : Set.MapsTo (fun f : Fan L T => f.2.val.val)
      (↑(fanIncidents (.diagonal g m)) : Set (Fan L T))
      (↑({m - 1, m - 2} : Finset ℕ) : Set ℕ) := by
    intro f hf
    have h := (diagonal_mem_fan_iff f.1 g m f.2.val.val f.2.property).mp
      (Finset.mem_filter.mp hf).2
    change f.2.val.val ∈ ({m - 1, m - 2} : Finset ℕ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card_of_injOn (fun f : Fan L T => f.2.val.val) hm
    (diagonal_fan_index_injective g m)).trans Finset.card_le_two

/-- The complete actual fan inventory has at most two triangles on every
edge; this is derived uniformly for real, dummy and diagonal edges. -/
theorem fanIncidents_card_le_two {L T : ℕ} (e : Edge L T) :
    (fanIncidents e).card ≤ 2 := by
  cases e with
  | original b =>
    exact (fanIncidents_original_card_le b).trans (faceIncidents_original_card_le_two b)
  | diagonal f k => exact fanIncidents_diagonal_card_le_two f k

theorem mixed_triangle_card_le_two {V E : Type*} [DecidableEq E]
    (ends : E → V × V) (σ : V → Bool) (tri : Finset E)
    (ht : GenuineTriangle ends tri) : (tri.filter (mixed ends σ)).card ≤ 2 := by
  classical
  rcases ht with ⟨u, v, w, a, b, c, _, _, _, rfl, ha, hb, hc⟩
  have hn : ¬ mixed ends σ a ∨ ¬ mixed ends σ b ∨ ¬ mixed ends σ c := by
    simp only [mixed_iff_of_connects ends σ ha, mixed_iff_of_connects ends σ hb,
      mixed_iff_of_connects ends σ hc]
    cases σ u <;> cases σ v <;> cases σ w <;> decide
  rcases hn with hn | hn | hn
  · have hs : ({a, b, c} : Finset E).filter (mixed ends σ) ⊆ {b, c} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      aesop
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  · have hs : ({a, b, c} : Finset E).filter (mixed ends σ) ⊆ {a, c} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      aesop
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  · have hs : ({a, b, c} : Finset E).filter (mixed ends σ) ⊆ {a, b} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      aesop
    exact (Finset.card_le_card hs).trans Finset.card_le_two

theorem mixed_triangle_partner_unique {V E : Type*} [DecidableEq E]
    (ends : E → V × V) (σ : V → Bool) (tri : Finset E)
    (ht : GenuineTriangle ends tri) {e a b : E}
    (he : e ∈ tri) (ha : a ∈ tri) (hb : b ∈ tri)
    (hem : mixed ends σ e) (ham : mixed ends σ a) (hbm : mixed ends σ b)
    (hea : e ≠ a) (heb : e ≠ b) : a = b := by
  classical
  by_contra hab
  have hs : ({e, a, b} : Finset E) ⊆ tri.filter (mixed ends σ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he, hem⟩
    · exact Finset.mem_filter.mpr ⟨ha, ham⟩
    · exact Finset.mem_filter.mpr ⟨hb, hbm⟩
  have hcard := (Finset.card_le_card hs).trans (mixed_triangle_card_le_two ends σ tri ht)
  simp [hea, heb, hab] at hcard

noncomputable def neighbors {L T : ℕ} (σ : RawVertex → Bool) (e : Edge L T) : Finset (Edge L T) := by
  classical
  exact (inventory L T).filter (triangleAdjacent actualEnds (triangles L T) σ e)

theorem mem_neighbors_iff {L T : ℕ} (σ : RawVertex → Bool) (e f : Edge L T) :
    f ∈ neighbors σ e ↔ triangleAdjacent actualEnds (triangles L T) σ e f := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    rcases h with ⟨hne, hem, hfm, tri, ht, he, hf⟩
    exact Finset.mem_filter.mpr ⟨triangle_mem_inventory ht hf,
      hne, hem, hfm, tri, ht, he, hf⟩

theorem neighbor_has_fan {L T : ℕ} (σ : RawVertex → Bool) {e a : Edge L T}
    (ha : a ∈ neighbors σ e) : ∃ f ∈ fanIncidents e, a ∈ fanTri f := by
  classical
  rcases (mem_neighbors_iff σ e a).mp ha with ⟨_, _, _, tri, ht, he, ha⟩
  rw [triangles_eq_image] at ht
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, ha⟩

/-- At a mixed edge, each incident genuine triangle provides at most one
continuation. This uses the actual indexed triangles and their endpoint
realization, with no graph degree premise. -/
theorem neighbors_card_le_fanIncidents {L T : ℕ} (σ : RawVertex → Bool) (e : Edge L T) :
    (neighbors σ e).card ≤ (fanIncidents e).card := by
  classical
  have hex (a : neighbors σ e) : ∃ f : fanIncidents e, a.val ∈ fanTri f.val := by
    obtain ⟨f, hf, ha⟩ := neighbor_has_fan σ a.property
    exact ⟨⟨f, hf⟩, ha⟩
  let enc (a : neighbors σ e) : fanIncidents e := Classical.choose (hex a)
  have henc (a : neighbors σ e) : a.val ∈ fanTri (enc a).val := Classical.choose_spec (hex a)
  apply Finset.card_le_card_of_injective (f := enc)
  intro a b hab
  apply Subtype.ext
  have ha := (mem_neighbors_iff σ e a.val).mp a.property
  have hb := (mem_neighbors_iff σ e b.val).mp b.property
  have hf : fanTri (enc a).val ∈ triangles L T := by
    rw [triangles_eq_image]
    exact Finset.mem_image.mpr ⟨(enc a).val, Finset.mem_univ _, rfl⟩
  have hbe : b.val ∈ fanTri (enc a).val := by rw [hab]; exact henc b
  exact mixed_triangle_partner_unique actualEnds σ (fanTri (enc a).val)
    (actual_triangles_genuine hf) (Finset.mem_filter.mp (enc a).property).2
    (henc a) hbe ha.2.1 ha.2.2.1 hb.2.2.1 ha.1 hb.1

theorem neighbors_card_le_two {L T : ℕ} (σ : RawVertex → Bool) (e : Edge L T) :
    (neighbors σ e).card ≤ 2 :=
  (neighbors_card_le_fanIncidents σ e).trans (fanIncidents_card_le_two e)

theorem left_neighbors_card_le_one {L T : ℕ} (σ : RawVertex → Bool) (e : RealEdge L T)
    (he : (edgeSite e).val = 0) : (neighbors σ (encodeRealEdge e)).card ≤ 1 :=
  (neighbors_card_le_fanIncidents σ (encodeRealEdge e)).trans (fanIncidents_left_card_le_one e he)

theorem right_neighbors_card_le_one {L T : ℕ} (σ : RawVertex → Bool) (e : RealEdge L T)
    (he : (edgeSite e).val = L - 1) : (neighbors σ (encodeRealEdge e)).card ≤ 1 :=
  (neighbors_card_le_fanIncidents σ (encodeRealEdge e)).trans (fanIncidents_right_card_le_one e he)

end Research.BrickworkPathCounting
