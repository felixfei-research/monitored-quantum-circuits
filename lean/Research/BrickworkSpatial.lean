import Research.BrickworkCochain
import Research.BrickworkPaths

/-!
# Single-anchor spatial components on an equivalent finite completion

The original physical gate graph is unchanged. The bottom is completed by
reference stubs whose spins are copied from the first matching gates, so
those stubs are never mixed and never counted as spatial real crossings.
The actual temporal fan inventory then supplies a finite disk completion
of the same boundary-conditioned spatial spin problem.
-/

namespace Research.BrickworkSpatial

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.BrickworkPathCounting
open Research.BrickworkLength Research.BrickworkPaths Research.BrickworkCochain
open Research.TemporalCore Research.ContourStokes
open scoped BigOperators

def IsDummy {L T : ℕ} : Edge L T → Prop
  | .original (.bottom _) | .original (.top _) => True
  | _ => False

noncomputable def dummyCrossings {L T : ℕ} (W : Finset (Edge L T)) : Finset (Edge L T) :=
  W.filter IsDummy

theorem dummy_fanIncidents_card_le_one {L T : ℕ} (e : Edge L T) (he : IsDummy e) :
    (fanIncidents e).card ≤ 1 := by
  cases e with
  | diagonal f k => exact False.elim he
  | original b =>
    cases b with
    | arrival t i => exact False.elim he
    | terminal i => exact False.elim he
    | bottom i => exact (fanIncidents_original_card_le _).trans (faceIncidents_bottom_card_le_one i)
    | top i => exact (fanIncidents_original_card_le _).trans (faceIncidents_top_card_le_one i)

theorem dummy_neighbors_card_le_one {L T : ℕ} (σ : RawVertex → Bool)
    (e : Edge L T) (he : IsDummy e) : (neighbors σ e).card ≤ 1 :=
  (neighbors_card_le_fanIncidents σ e).trans (dummy_fanIncidents_card_le_one e he)

theorem component_card_split_three {L T : ℕ} (W : Finset (Edge L T)) :
    W.card = (realCrossings W).card + (diagonalCrossings W).card + (dummyCrossings W).card := by
  have hr := Finset.natCast_card_filter (R := ℕ) (fun e : Edge L T => (realSite e).isSome) W
  have hd := Finset.natCast_card_filter (R := ℕ)
    (fun e : Edge L T => match e with | .diagonal _ _ => True | .original _ => False) W
  have hb := Finset.natCast_card_filter (R := ℕ) (@IsDummy L T) W
  change (realCrossings W).card = _ at hr
  change (diagonalCrossings W).card = _ at hd
  change (dummyCrossings W).card = _ at hb
  rw [hr, hd, hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _e ∈ W, (1 : ℕ) := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      cases e with
      | diagonal f k => simp [realSite, IsDummy]
      | original b => cases b <;> simp [realSite, IsDummy]

theorem faceIncidents_card_bound {L T : ℕ} (e : Edge L T) :
    (faceIncidents e).card ≤
      2 * (if (realSite e).isSome then 1 else 0) + (if IsDummy e then 1 else 0) := by
  cases e with
  | diagonal f k => simp [faceIncidents_diagonal_empty, realSite, IsDummy]
  | original b =>
    cases b with
    | arrival t i => simpa [realSite, IsDummy] using faceIncidents_original_card_le_two (L := L) (T := T) (.arrival t i)
    | terminal i => simpa [realSite, IsDummy] using faceIncidents_original_card_le_two (L := L) (T := T) (.terminal i)
    | bottom i => simpa [realSite, IsDummy] using faceIncidents_bottom_card_le_one (L := L) (T := T) i
    | top i => simpa [realSite, IsDummy] using faceIncidents_top_card_le_one (L := L) (T := T) i

theorem sum_faceBoundary_le_real_dummy {L T : ℕ} (W : Finset (Edge L T)) :
    (∑ f : Face L T, (faceBoundary W f).card) ≤
      2 * (realCrossings W).card + (dummyCrossings W).card := by
  rw [sum_faceBoundary_card]
  have hr := Finset.natCast_card_filter (R := ℕ) (fun e : Edge L T => (realSite e).isSome) W
  have hb := Finset.natCast_card_filter (R := ℕ) (@IsDummy L T) W
  change (realCrossings W).card = _ at hr
  change (dummyCrossings W).card = _ at hb
  rw [hr, hb, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => faceIncidents_card_bound e)

/-- General component length bound before imposing boundary conditions.
Only original boundary dummy crossings can add to the three-to-one charge. -/
theorem component_length_le_real_dummy {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hsub : W ⊆ inventory L T) :
    W.card ≤ 3 * (realCrossings W).card + 2 * (dummyCrossings W).card := by
  have hd : (diagonalCrossings W).card ≤
      2 * (realCrossings W).card + (dummyCrossings W).card := by
    rw [diagonalCrossings_card_sum]
    exact (Finset.sum_le_sum (fun f _ => face_diagonals_le_boundary σ W hW hsub f)).trans
      (sum_faceBoundary_le_real_dummy W)
  rw [component_card_split_three]
  omega

def ReferenceUnmixed {n : ℕ} (σ : RawVertex → Bool) : Prop :=
  ∀ i, i < 2 * n → σ (.input i) = σ (.gate 0 (gateLeft 0 i))

theorem reference_not_mem {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (href : ReferenceUnmixed (n := n) σ) (i : ℕ) (hi : i < 2 * n) :
    (Edge.original (.arrival 0 i) : Edge (2 * n) T) ∉ W := by
  intro he
  have hm := occurring_component_edges_mixed actualEnds (triangles (2 * n) T) σ hW _ he
  apply hm
  exact href i hi

theorem physicalCrossings_are_spatial {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (href : ReferenceUnmixed (n := n) σ)
    {e : RealEdge (2 * n) T} (he : e ∈ physicalCrossings W) : spatialEdge e := by
  cases e with
  | inr i => trivial
  | inl w =>
    have hw := (Finset.mem_filter.mp he).2
    change 0 < w.val.1.val
    apply Nat.pos_of_ne_zero
    intro ht
    have hh : encodeRealEdge (.inl w) = (Edge.original (.arrival 0 w.val.2.val) : Edge (2 * n) T) := by
      simp [encodeRealEdge, ht]
    exact reference_not_mem σ W hW href _ w.val.2.isLt (hh ▸ hw)

theorem spatialCrossings_eq_physical {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (href : ReferenceUnmixed (n := n) σ) :
    spatialCrossings W = physicalCrossings W := by
  apply Finset.filter_eq_self.mpr
  exact fun e he => physicalCrossings_are_spatial σ W hW href he

theorem dummy_component_path {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (a : Edge L T) (ha : a ∈ W) (hda : IsDummy a) :
    ∃ k, ∃ p : Research.AnchoredPaths.Path
      (triangleAdjacent actualEnds (triangles L T) σ) W a k,
      ∀ x, x ∈ W ↔ x ∈ Set.range p.vertex := by
  exact Research.AnchoredPaths.component_path
    (triangleAdjacent actualEnds (triangles L T) σ) (triangleAdjacent_symm σ)
    W a ha (component_relation_closed σ W hW) (component_connected_from σ W hW a ha)
    (fun x _ => (component_filter_neighbors_le σ W x).trans (neighbors_card_le_two σ x))
    ((component_filter_neighbors_le σ W a).trans (dummy_neighbors_card_le_one σ a hda))


theorem dummyCrossings_card_le_two {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (a : Edge L T) (ha : a ∈ W) (hda : IsDummy a) :
    (dummyCrossings W).card ≤ 2 := by
  obtain ⟨k, p, hcover⟩ := dummy_component_path σ W hW a ha hda
  exact Research.AnchoredPaths.degree_one_subset_card_le_two (triangleAdjacent_symm σ)
    p hcover (dummyCrossings W) (Finset.filter_subset _ _) (fun e he =>
      (component_filter_neighbors_le σ W e).trans
        (dummy_neighbors_card_le_one σ e (Finset.mem_filter.mp he).2))

/-- The manuscript's spatial length exponent for the same physical graph,
with reference stubs proved unmixed and at most two dummy boundary ports. -/
theorem spatial_component_length {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T) (href : ReferenceUnmixed (n := n) σ)
    (ha : spatialAnchor n T ∈ W) :
    W.card ≤ 3 * (spatialCrossings W).card + 4 := by
  have hd := dummyCrossings_card_le_two σ W hW (spatialAnchor n T) ha (show IsDummy _ from trivial)
  have hl := component_length_le_real_dummy σ W hW hsub
  rw [realCrossings_card_eq_physical W hsub, ← spatialCrossings_eq_physical σ W hW href] at hl
  omega

theorem spatial_component_minus_gates {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T) (href : ReferenceUnmixed (n := n) σ)
    (ha : spatialAnchor n T ∈ W) :
    (minusGateVertices σ W).card ≤ 3 * (spatialCrossings W).card + 4 :=
  (minusGateVertices_card_le σ W hW).trans (spatial_component_length σ W hW hsub href ha)

theorem spatial_fan_path_representation {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (ha : spatialAnchor n T ∈ W) :
    ∃ k, ∃ p : Research.FanPathEncoding.Path (@fanTri (2 * n) T) (spatialAnchor n T) k,
      Finset.univ.image p.vertex = W ∧ k + 1 = W.card := by
  obtain ⟨k, p, hcover⟩ := dummy_component_path σ W hW (spatialAnchor n T) ha (by trivial)
  have hr : Finset.univ.image p.vertex = W := by
    ext x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using (hcover x).symm
  have hc : k + 1 = W.card := by
    rw [← hr, Finset.card_image_of_injective _ p.injective]
    simp
  exact ⟨k, lift_path_to_fans σ W hW (spatialAnchor n T) p, hr, hc⟩

def SpatialWitness {n T : ℕ} (W : Finset (Edge (2 * n) T)) : Prop :=
  ∃ σ : RawVertex → Bool,
    (∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i)) ∧
    ReferenceUnmixed (n := n) σ ∧
    occurs actualEnds (triangles (2 * n) T) σ W ∧ spatialAnchor n T ∈ W

/-- All actual complete components from the fixed half-chain top anchor,
with exactly the stated number of nonreference physical crossings. -/
noncomputable def spatialWalls (n T r : ℕ) : Finset (Finset (Edge (2 * n) T)) :=
  (inventory (2 * n) T).powerset.filter
    (fun W => (spatialCrossings W).card = r ∧ SpatialWitness W)

theorem spatial_wall_presentation {n T r : ℕ} (W : Finset (Edge (2 * n) T))
    (hW : W ∈ spatialWalls n T r) :
    Nonempty (Research.FanPathEncoding.Presentation (@fanTri (2 * n) T)
      {spatialAnchor n T} (3 * r + 4) W) := by
  have hm := Finset.mem_filter.mp hW
  have hsub : W ⊆ inventory (2 * n) T := Finset.mem_powerset.mp hm.1
  rcases hm.2 with ⟨hr, σ, _, href, hocc, ha⟩
  obtain ⟨k, p, hrange, hcard⟩ := spatial_fan_path_representation σ W hocc ha
  have hlen := spatial_component_length σ W hocc hsub href ha
  have hk : k < 3 * r + 4 := by rw [hr] at hlen; omega
  exact ⟨{ anchor := ⟨spatialAnchor n T, Finset.mem_singleton_self _⟩
           steps := ⟨k, hk⟩
           path := p
           range_eq := hrange }⟩

/-- The height-independent `16 * 8^r` bound follows from the actual fixed
anchor and proved length estimate, with no supplied counting hypothesis. -/
theorem spatial_wall_count {n T : ℕ} (r : ℕ) :
    (spatialWalls n T r).card < 16 * 8 ^ r := by
  have h := Research.FanPathEncoding.family_card_le (@fanTri (2 * n) T) fanTri_card_le_three
    (fun e => fanIncidents_card_le_two e) {spatialAnchor n T}
    (fun e he => by
      have heq := Finset.mem_singleton.mp he
      subst e
      exact dummy_fanIncidents_card_le_one _ (by trivial))
    (spatialWalls n T r) (3 * r + 4) spatial_wall_presentation
  have hp : (2 : ℕ) ^ (3 * r + 4) = 16 * 8 ^ r := by
    rw [pow_add, pow_mul]
    norm_num
    omega
  simp only [Finset.card_singleton, one_mul, hp] at h
  have hpos : 0 < 16 * (8 : ℕ) ^ r := Nat.mul_pos (by decide) (pow_pos (by decide) r)
  omega

theorem spatial_wall_capacity {n T r : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ spatialWalls n T r) : n ≤ r := by
  have hm := (Finset.mem_filter.mp hW).2
  obtain ⟨σ, hσ, _, hocc, ha⟩ := hm.2
  simpa only [hm.1] using spatial_component_capacity hn hT σ W hocc hσ ha

end Research.BrickworkSpatial
