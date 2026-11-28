import Research.BrickworkPathCounting

/-!
# Charging actual fan diagonals to physical contour crossings

Every original face has at most two fan diagonals. A complete component
using one must touch its original boundary. The restricted oriented
face-cycle sum then forces at least two boundary edges in the component.
This is the local charging mechanism for the temporal length estimate.
-/

namespace Research.BrickworkLength

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.BrickworkPathCounting
open Research.TemporalCore Research.ContourStokes
open scoped BigOperators

theorem mixed_triangle_has_partner {V E : Type*} [DecidableEq E]
    (ends : E → V × V) (σ : V → Bool) (tri : Finset E)
    (ht : GenuineTriangle ends tri) {e : E} (he : e ∈ tri) (hem : mixed ends σ e) :
    ∃ a ∈ tri, a ≠ e ∧ mixed ends σ a := by
  classical
  rcases ht with ⟨u, v, w, a, b, c, huv, hvw, hwu, rfl, ha, hb, hc⟩
  have hab : a ≠ b := by
    intro h
    subst b
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      have hp := ha.symm.trans hb <;> simp_all [Prod.mk.injEq]
  have hbc : b ≠ c := by
    intro h
    subst c
    rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      have hp := hb.symm.trans hc <;> simp_all [Prod.mk.injEq]
  have hca : c ≠ a := by
    intro h
    subst c
    rcases hc with hc | hc <;> rcases ha with ha | ha <;>
      have hp := hc.symm.trans ha <;> simp_all [Prod.mk.injEq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  all_goals
    cases hu : σ u <;> cases hv : σ v <;> cases hw : σ w <;>
      simp_all [mixed_iff_of_connects ends σ ha, mixed_iff_of_connects ends σ hb,
        mixed_iff_of_connects ends σ hc, ne_comm]

theorem fanTriangle_mem {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k + 2 < (boundary f).length) : fanTriangle f k ∈ triangles L T := by
  classical
  have hk3 : k < 3 := by have := (boundary_length f).2; omega
  exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨⟨k, hk3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩⟩

theorem component_triangle_partner {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (tri : Finset (Edge L T)) (ht : tri ∈ triangles L T) {e : Edge L T}
    (he : e ∈ W) (het : e ∈ tri) :
    ∃ a ∈ W, a ∈ tri ∧ a ≠ e := by
  obtain ⟨a, hat, hne, ham⟩ := mixed_triangle_has_partner actualEnds σ tri
    (actual_triangles_genuine ht) het
    (occurring_component_edges_mixed actualEnds (triangles L T) σ hW e he)
  exact ⟨a, same_triangle_stays_in_component actualEnds (triangles L T) σ hW ht he het hat ham,
    hat, hne⟩

theorem diagonal_inventory_index {L T : ℕ} (f : Face L T) (m : ℕ)
    (he : Edge.diagonal f m ∈ inventory L T) :
    2 ≤ m ∧ m + 1 < (boundary f).length := by
  classical
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp he
    cases w <;> simp [encodeRealEdge] at hw
  · obtain ⟨tri, ht, he⟩ := Finset.mem_biUnion.mp he
    rw [triangles_eq_image] at ht
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ht
    have h := (diagonal_mem_fan_iff g.1 f m g.2.val.val g.2.property).mp he
    rw [h.1]
    have hk := g.2.property
    omega

/-- Any component diagonal reaches an original boundary edge of the same
face through one of the fan's two outer triangles. -/
theorem diagonal_touches_face_boundary {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) (f : Face L T) (m : ℕ) (he : Edge.diagonal f m ∈ W) :
    ∃ a ∈ W, a ∈ boundary f := by
  classical
  have hi := diagonal_inventory_index f m (hsub he)
  have hn := boundary_length f
  by_cases hm : m = 2
  · subst m
    have hlen : 3 ≠ (boundary f).length := by omega
    have hetri : Edge.diagonal f 2 ∈ fanTriangle f 0 := by simp [fanTriangle, hlen]
    obtain ⟨a, haW, hat, hne⟩ := component_triangle_partner σ W hW (fanTriangle f 0)
      (fanTriangle_mem f 0 (by omega)) he hetri
    have hat' : a = boundaryAt f 0 ∨ a = boundaryAt f 1 := by
      simpa [fanTriangle, hlen, hne] using hat
    rcases hat' with rfl | rfl
    · exact ⟨_, haW, boundaryAt_mem f 0 (by omega)⟩
    · exact ⟨_, haW, boundaryAt_mem f 1 (by omega)⟩
  · have hm3 : m = 3 := by omega
    have hlen : (boundary f).length = 5 := by omega
    subst m
    have hetri : Edge.diagonal f 3 ∈ fanTriangle f 2 := by simp [fanTriangle, hlen]
    obtain ⟨a, haW, hat, hne⟩ := component_triangle_partner σ W hW (fanTriangle f 2)
      (fanTriangle_mem f 2 (by omega)) he hetri
    have hat' : a = boundaryAt f 3 ∨ a = boundaryAt f 4 := by
      simpa [fanTriangle, hlen, hne] using hat
    rcases hat' with rfl | rfl
    · exact ⟨_, haW, boundaryAt_mem f 3 (by omega)⟩
    · exact ⟨_, haW, boundaryAt_mem f 4 (by omega)⟩

theorem component_face_cycle_zero {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) (f : Face L T) :
    (∑ e ∈ W, faceCoefficient f e * spinGradient actualEnds σ e) = 0 := by
  classical
  simp_rw [← fan_sum_coefficient f, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hkg := (Finset.mem_filter.mp hk).2
  exact restricted_face_cycle_zero actualEnds (triangles L T) σ hW (fanTriangle_mem f k.val hkg)
    (fanCoefficient f k.val) (fanCoefficient_support f k.val) (fan_cycle_zero f k.val hkg σ)

noncomputable def faceBoundary {L T : ℕ} (W : Finset (Edge L T)) (f : Face L T) : Finset (Edge L T) := by
  classical
  exact W.filter (fun e => e ∈ boundary f)

noncomputable def faceDiagonals {L T : ℕ} (W : Finset (Edge L T)) (f : Face L T) : Finset (Edge L T) := by
  classical
  exact W.filter (fun e => ∃ k, e = .diagonal f k)

theorem faceBoundary_cycle_zero {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) (f : Face L T) :
    (∑ e ∈ faceBoundary W f, faceCoefficient f e * spinGradient actualEnds σ e) = 0 := by
  have heq : (∑ e ∈ faceBoundary W f, faceCoefficient f e * spinGradient actualEnds σ e) =
      ∑ e ∈ W, faceCoefficient f e * spinGradient actualEnds σ e := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e heW he
    have hn : e ∉ boundary f := fun hn => he (Finset.mem_filter.mpr ⟨heW, hn⟩)
    simp [faceCoefficient, hn]
  exact heq.trans (component_face_cycle_zero σ W hW f)

theorem faceCoefficient_ne_zero {L T : ℕ} (f : Face L T) (e : Edge L T)
    (he : e ∈ boundary f) : faceCoefficient f e ≠ 0 := by
  cases e with
  | diagonal g k => exact False.elim (diagonal_not_mem_boundary f g k he)
  | original b =>
    simp only [faceCoefficient, if_pos he]
    cases b <;> simp only [originalSign]
    all_goals try split_ifs
    all_goals norm_num

theorem faceBoundary_card_ge_two_of_diagonal {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) (f : Face L T) (m : ℕ) (he : Edge.diagonal f m ∈ W) :
    2 ≤ (faceBoundary W f).card := by
  classical
  obtain ⟨a, haW, hab⟩ := diagonal_touches_face_boundary σ W hW hsub f m he
  have ha : a ∈ faceBoundary W f := Finset.mem_filter.mpr ⟨haW, hab⟩
  by_contra hn
  have hcard : (faceBoundary W f).card ≤ 1 := by omega
  have hsingleton : faceBoundary W f = {a} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      exact Finset.card_le_one.mp hcard b hb a ha
    · rintro rfl
      exact ha
  have hz := faceBoundary_cycle_zero σ W hW f
  rw [hsingleton, Finset.sum_singleton] at hz
  have hgrad : spinGradient actualEnds σ a ≠ 0 := by
    intro hg
    exact ((spinGradient_eq_zero_iff actualEnds σ a).mp hg)
      (occurring_component_edges_mixed actualEnds (triangles L T) σ hW a haW)
  exact (mul_ne_zero (faceCoefficient_ne_zero f a hab) hgrad) hz

theorem faceDiagonals_card_le_two {L T : ℕ} (W : Finset (Edge L T))
    (hsub : W ⊆ inventory L T) (f : Face L T) : (faceDiagonals W f).card ≤ 2 := by
  classical
  have hs : faceDiagonals W f ⊆ {.diagonal f 2, .diagonal f 3} := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heW, m, rfl⟩
    have hm := diagonal_inventory_index f m (hsub heW)
    have hn := (boundary_length f).2
    have hcases : m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl <;> simp
  exact (Finset.card_le_card hs).trans Finset.card_le_two

/-- Local diagonal charge: the at-most-two fan diagonals of a face are
paid for by at least two original boundary crossings of the same component. -/
theorem face_diagonals_le_boundary {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) (f : Face L T) :
    (faceDiagonals W f).card ≤ (faceBoundary W f).card := by
  classical
  by_cases hn : (faceDiagonals W f).Nonempty
  · obtain ⟨e, he⟩ := hn
    rcases Finset.mem_filter.mp he with ⟨heW, m, rfl⟩
    exact (faceDiagonals_card_le_two W hsub f).trans
      (faceBoundary_card_ge_two_of_diagonal σ W hW hsub f m heW)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem inventory_valid {L T : ℕ} {e : Edge L T} (he : e ∈ inventory L T) : Valid e := by
  classical
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    exact encodeRealEdge_valid w
  · obtain ⟨tri, ht, he⟩ := Finset.mem_biUnion.mp he
    exact triangle_valid ht e he

theorem component_edge_real_or_diagonal {L T : ℕ} (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) {e : Edge L T} (he : e ∈ W) :
    (∃ i, realSite e = some i) ∨ ∃ f k, e = .diagonal f k := by
  have hv := inventory_valid (hsub he)
  have hm := occurring_component_edges_mixed actualEnds (triangles L T) σ hW e he
  cases e with
  | diagonal f k => exact Or.inr ⟨f, k, rfl⟩
  | original b =>
    cases b with
    | arrival t i => exact Or.inl ⟨i, rfl⟩
    | terminal i => exact Or.inl ⟨i, rfl⟩
    | bottom i =>
      have hi : i + 1 < L := hv
      simp [mixed, actualEnds, bondEnds, hbottom i (by omega), hbottom (i + 1) hi] at hm
    | top i =>
      have hi : i + 1 < L := hv
      simp [mixed, actualEnds, bondEnds, htop i (by omega), htop (i + 1) hi] at hm

noncomputable def diagonalCrossings {L T : ℕ} (W : Finset (Edge L T)) : Finset (Edge L T) := by
  classical
  exact W.filter (fun e => match e with | .diagonal _ _ => True | .original _ => False)

theorem component_card_split {L T : ℕ} (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) :
    W.card = (realCrossings W).card + (diagonalCrossings W).card := by
  classical
  have heq : W = realCrossings W ∪ diagonalCrossings W := by
    ext e
    constructor
    · intro he
      rcases component_edge_real_or_diagonal σ hbottom htop W hW hsub he with
        ⟨i, hi⟩ | ⟨f, k, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, by simp [hi]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, trivial⟩)
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · exact (Finset.mem_filter.mp he).1
      · exact (Finset.mem_filter.mp he).1
  have hd : Disjoint (realCrossings W) (diagonalCrossings W) := by
    apply Finset.disjoint_left.mpr
    intro e he hd
    have hr := (Finset.mem_filter.mp he).2
    have hd := (Finset.mem_filter.mp hd).2
    cases e with
    | original b => exact hd
    | diagonal f k => simp [realSite] at hr
  exact (congrArg Finset.card heq).trans (Finset.card_union_of_disjoint hd)

theorem diagonalCrossings_card_sum {L T : ℕ} (W : Finset (Edge L T)) :
    (diagonalCrossings W).card = ∑ f : Face L T, (faceDiagonals W f).card := by
  classical
  have heq : Finset.univ.biUnion (faceDiagonals W) = diagonalCrossings W := by
    ext e
    constructor
    · intro he
      obtain ⟨f, _, he⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_filter.mp he with ⟨heW, k, rfl⟩
      exact Finset.mem_filter.mpr ⟨heW, trivial⟩
    · intro he
      rcases Finset.mem_filter.mp he with ⟨heW, he⟩
      cases e with
      | original b => exact False.elim he
      | diagonal f k =>
        exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨heW, k, rfl⟩⟩
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Face L T)) : Set (Face L T))
      (faceDiagonals W) := by
    intro f _ g _ hfg
    apply Finset.disjoint_left.mpr
    intro e he hg
    rcases Finset.mem_filter.mp he with ⟨_, k, hk⟩
    rcases Finset.mem_filter.mp hg with ⟨_, m, hm⟩
    exact hfg (Edge.diagonal.inj (hk.symm.trans hm)).1
  rw [← heq]
  exact Finset.card_biUnion hd

theorem sum_faceBoundary_card {L T : ℕ} (W : Finset (Edge L T)) :
    (∑ f : Face L T, (faceBoundary W f).card) = ∑ e ∈ W, (faceIncidents e).card := by
  classical
  calc
    _ = ∑ f : Face L T, ∑ e ∈ W, if e ∈ boundary f then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.natCast_card_filter (fun e => e ∈ boundary f) W
    _ = ∑ e ∈ W, ∑ f : Face L T, if e ∈ boundary f then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_boole (fun f => e ∈ boundary f) Finset.univ

theorem faceIncidents_diagonal_empty {L T : ℕ} (f : Face L T) (k : ℕ) :
    faceIncidents (.diagonal f k) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  exact diagonal_not_mem_boundary g f k (Finset.mem_filter.mp hg).2

theorem sum_faceBoundary_le_twice_real {L T : ℕ} (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) :
    (∑ f : Face L T, (faceBoundary W f).card) ≤ 2 * (realCrossings W).card := by
  classical
  rw [sum_faceBoundary_card]
  have heq : (∑ e ∈ realCrossings W, (faceIncidents e).card) =
      ∑ e ∈ W, (faceIncidents e).card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e heW he
    rcases component_edge_real_or_diagonal σ hbottom htop W hW hsub heW with
      ⟨i, hi⟩ | ⟨f, k, rfl⟩
    · exact False.elim (he (Finset.mem_filter.mpr ⟨heW, by simp [hi]⟩))
    · simp [faceIncidents_diagonal_empty]
  rw [← heq]
  calc
    _ ≤ ∑ _e ∈ realCrossings W, 2 := by
      apply Finset.sum_le_sum
      intro e he
      have hv := inventory_valid (hsub (Finset.mem_filter.mp he).1)
      have hs := (Finset.mem_filter.mp he).2
      cases hh : realSite e with
      | none => simp [hh] at hs
      | some i =>
        obtain ⟨w, hw, _⟩ := real_valid_decodes hv hh
        simpa only [hw] using faceIncidents_real_card_le_two w
    _ = _ := by simp [Nat.mul_comm]

theorem realCrossings_card_eq_physical {L T : ℕ} (W : Finset (Edge L T))
    (hsub : W ⊆ inventory L T) : (realCrossings W).card = (physicalCrossings W).card := by
  classical
  have heq : (physicalCrossings W).image encodeRealEdge = realCrossings W := by
    ext e
    constructor
    · intro he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, by simp [encodeRealEdge_site]⟩
    · intro he
      have hW := (Finset.mem_filter.mp he).1
      have hs := (Finset.mem_filter.mp he).2
      have hv := inventory_valid (hsub hW)
      cases hh : realSite e with
      | none => simp [hh] at hs
      | some i =>
        obtain ⟨w, hw, _⟩ := real_valid_decodes hv hh
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hw]; exact hW⟩, hw⟩
  rw [← heq]
  exact Finset.card_image_of_injective _ encodeRealEdge_injective

/-- For the temporal fixed-boundary problem every complete component
contains at most three triangulated crossings per physical real crossing.
All dummy boundary bonds are proved monochromatic; no length bound is assumed. -/
theorem temporal_component_length_le_three_real {L T : ℕ} (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) : W.card ≤ 3 * (physicalCrossings W).card := by
  have hdiag : (diagonalCrossings W).card ≤ 2 * (realCrossings W).card := by
    rw [diagonalCrossings_card_sum]
    exact (Finset.sum_le_sum (fun f _ => face_diagonals_le_boundary σ W hW hsub f)).trans
      (sum_faceBoundary_le_twice_real σ hbottom htop W hW hsub)
  have hcard := component_card_split σ hbottom htop W hW hsub
  have hreal := realCrossings_card_eq_physical W hsub
  omega

end Research.BrickworkLength
