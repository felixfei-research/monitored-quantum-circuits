import Research.BrickworkPaths
import Research.QuantumVertexRegister

/-!
# Canonical positive-wall cylinders on the actual finite gate spins

The spin index is the valid physical matching-gate inventory. Its extension
to raw coordinates fixes reference spins to false and output spins to true.
Positive component flux fixes the entire endpoint prescription, so no
independent orientation or coverage hypothesis is needed.
-/

namespace Research.BrickworkCylinders

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.BrickworkPathCounting
open Research.BrickworkLength Research.BrickworkPaths Research.TemporalCore Research.ContourStokes
open Research.QuantumVertexRegister
open scoped BigOperators

def flipSpin (σ : RawVertex → Bool) : RawVertex → Bool := fun v => !(σ v)

theorem mixed_flipSpin {L T : ℕ} (σ : RawVertex → Bool) (e : Edge L T) :
    mixed actualEnds (flipSpin σ) e ↔ mixed actualEnds σ e := by
  unfold mixed flipSpin
  cases σ (actualEnds e).1 <;> cases σ (actualEnds e).2 <;> decide

theorem occurs_flipSpin_iff {L T : ℕ} (σ : RawVertex → Bool) (W : Finset (Edge L T)) :
    occurs actualEnds (triangles L T) (flipSpin σ) W ↔ occurs actualEnds (triangles L T) σ W := by
  have hr : triangleAdjacent actualEnds (triangles L T) (flipSpin σ) =
      triangleAdjacent actualEnds (triangles L T) σ := by
    funext e f
    apply propext
    simp only [triangleAdjacent, mixed_flipSpin]
  simp only [occurs, hr, mixed_flipSpin]

theorem gradient_of_complement {L T : ℕ} (σ₀ σ : RawVertex → Bool) (e : Edge L T)
    (h₁ : σ (actualEnds e).1 = !(σ₀ (actualEnds e).1))
    (h₂ : σ (actualEnds e).2 = !(σ₀ (actualEnds e).2)) :
    spinGradient actualEnds σ e = -spinGradient actualEnds σ₀ e := by
  simp only [spinGradient, h₁, h₂]
  cases σ₀ (actualEnds e).1 <;> cases σ₀ (actualEnds e).2 <;> decide

/-- A whole connected mixed component has only two endpoint orientations.
Two positive-flux occurrences choose the same one, since reversing it
negates the component's physical left flux. -/
theorem positive_flux_determines_endpoint_spins {L T : ℕ}
    (σ₀ σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW₀ : occurs actualEnds (triangles L T) σ₀ W)
    (hW : occurs actualEnds (triangles L T) σ W)
    (hp₀ : 0 < flux σ₀ 0 W) (hp : 0 < flux σ 0 W) :
    agreesOnWall actualEnds W σ₀ σ := by
  classical
  obtain ⟨a, ha, _, _⟩ := positive_flux_anchor σ₀ W hp₀
  let x := (actualEnds (encodeRealEdge a)).1
  by_cases hx : σ x = σ₀ x
  · exact component_orientation_determines_endpoint_spins actualEnds (triangles L T)
      (fun _ ht => actual_triangles_genuine ht) σ₀ σ W hW₀ hW (encodeRealEdge a) ha x
      (Or.inl rfl) hx
  · have hx' : σ x = flipSpin σ₀ x := Bool.eq_not_of_ne hx
    have hflip := (occurs_flipSpin_iff σ₀ W).mpr hW₀
    have hagree := component_orientation_determines_endpoint_spins actualEnds (triangles L T)
      (fun _ ht => actual_triangles_genuine ht) (flipSpin σ₀) σ W hflip hW (encodeRealEdge a) ha x
      (Or.inl rfl) hx'
    have hneg : flux σ 0 W = -flux σ₀ 0 W := by
      unfold flux
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e he
      have h₁ := hagree e he (actualEnds e).1 (Or.inl rfl)
      have h₂ := hagree e he (actualEnds e).2 (Or.inr rfl)
      unfold siteFlux
      by_cases hv : Valid e ∧ realSite e = some 0
      · rw [if_pos hv, if_pos hv]
        exact gradient_of_complement σ₀ σ e h₁ h₂
      · simp [hv]
    omega

theorem flux_eq_of_agreesOnWall {L T : ℕ} (σ₀ σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (h : agreesOnWall actualEnds W σ₀ σ) (i : ℕ) :
    flux σ i W = flux σ₀ i W := by
  apply Finset.sum_congr rfl
  intro e he
  have h₁ := h e he (actualEnds e).1 (Or.inl rfl)
  have h₂ := h e he (actualEnds e).2 (Or.inr rfl)
  simp [siteFlux, spinGradient, h₁, h₂]

def gateVertex {n T : ℕ} (g : GateIndex n T) : RawVertex := .gate g.val.1.val g.val.2.val

def GateRealized (n T : ℕ) : RawVertex → Prop
  | .gate t j => t < T ∧ j % 2 = t % 2 ∧ j + 1 < 2 * n
  | _ => True

theorem realized_gate_exists {n T t j : ℕ} (hv : GateRealized n T (.gate t j)) :
    ∃ g : GateIndex n T, gateVertex g = .gate t j := by
  exact ⟨⟨(⟨t, hv.1⟩, ⟨j, by have := hv.2.2; omega⟩), hv.2⟩, rfl⟩

theorem active_gate_realized {n T t : ℕ} (ht : t < T) (i : Fin (2 * n))
    (ha : active (2 * n) t i.val) : GateRealized n T (.gate t (gateLeft t i.val)) := by
  have h := active_gate_valid i.isLt ha
  exact ⟨ht, h.1, h.2.1⟩

theorem rawFrontier_gate_realized {n T t : ℕ} (ht : t ≤ T) (i : Fin (2 * n)) :
    GateRealized n T (rawFrontier (2 * n) t i.val) := by
  by_cases ht0 : t = 0
  · simp [rawFrontier, ht0, GateRealized]
  · simp only [rawFrontier, if_neg ht0]
    exact active_gate_realized (by have := ownerTime_le (2 * n) (t - 1) i.val; omega)
      i (ownerTime_active (2 * n) (t - 1) i.val)

theorem face_vertices_gate_realized {n T : ℕ} (f : Face (2 * n) T) :
    ∀ v ∈ vertices f, GateRealized n T v := by
  rcases f with ⟨⟨q, t, j⟩, hf⟩
  fin_cases q <;> simp [admissible] at hf <;> simp [vertices, GateRealized] <;> omega

theorem vertexAt_gate_realized {n T : ℕ} (f : Face (2 * n) T) (k : ℕ) :
    GateRealized n T (vertexAt f k) := by
  unfold vertexAt
  by_cases hk : k < (vertices f).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact face_vertices_gate_realized f _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    trivial

theorem actualEnds_gate_realized {n T : ℕ} (e : Edge (2 * n) T) (he : Valid e) :
    GateRealized n T (actualEnds e).1 ∧ GateRealized n T (actualEnds e).2 := by
  cases e with
  | diagonal f k => exact ⟨vertexAt_gate_realized f 0, vertexAt_gate_realized f k⟩
  | original b =>
    cases b with
    | arrival t i =>
      exact ⟨rawFrontier_gate_realized (Nat.le_of_lt he.1) ⟨i, he.2.1⟩,
        active_gate_realized he.1 ⟨i, he.2.1⟩ he.2.2⟩
    | terminal i => exact ⟨rawFrontier_gate_realized (Nat.le_refl T) ⟨i, he⟩, trivial⟩
    | bottom i => exact ⟨trivial, trivial⟩
    | top i => exact ⟨trivial, trivial⟩

theorem wallEndpoints_gate_realized {n T : ℕ} (W : Finset (Edge (2 * n) T))
    (hsub : W ⊆ inventory (2 * n) T) {v : RawVertex} (hv : v ∈ wallEndpoints actualEnds W) :
    GateRealized n T v := by
  obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
  have hg := actualEnds_gate_realized e (inventory_valid (hsub he))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact hg.1
  · exact hg.2

def gateExtension {n T : ℕ} (θ : GateIndex n T → Bool) : RawVertex → Bool
  | .input _ => false
  | .output _ => true
  | .gate t j =>
    if h : t < T ∧ j % 2 = t % 2 ∧ j + 1 < 2 * n then
      θ ⟨(⟨t, h.1⟩, ⟨j, by have := h.2.2; omega⟩), h.2⟩
    else false

theorem gateExtension_at_gate {n T : ℕ} (θ : GateIndex n T → Bool) (g : GateIndex n T) :
    gateExtension θ (gateVertex g) = θ g := by
  rcases g with ⟨⟨t, j⟩, hp, hl⟩
  simp [gateExtension, gateVertex, t.isLt, hp, hl]

noncomputable def gateEndpoints {n T : ℕ} (W : Finset (Edge (2 * n) T)) : Finset (GateIndex n T) := by
  classical
  exact Finset.univ.filter (fun g => gateVertex g ∈ wallEndpoints actualEnds W)

theorem agreesOnWall_iff_gate_endpoints {n T : ℕ} (θ₀ θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) (hsub : W ⊆ inventory (2 * n) T) :
    agreesOnWall actualEnds W (gateExtension θ₀) (gateExtension θ) ↔
      ∀ g ∈ gateEndpoints W, θ g = θ₀ g := by
  rw [agreesOnWall_iff_endpoints]
  constructor
  · intro h g hg
    have he := h (gateVertex g) (Finset.mem_filter.mp hg).2
    simpa only [gateExtension_at_gate] using he
  · intro h v hv
    cases v with
    | input i => rfl
    | output i => rfl
    | gate t j =>
      obtain ⟨g, hg⟩ := realized_gate_exists (wallEndpoints_gate_realized W hsub hv)
      have hmem : g ∈ gateEndpoints W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hg]; exact hv⟩
      have he := h g hmem
      simpa only [← gateExtension_at_gate θ g, ← gateExtension_at_gate θ₀ g, hg] using he


def PositiveOccurs {n T : ℕ} (θ : GateIndex n T → Bool)
    (W : Finset (Edge (2 * n) T)) : Prop :=
  occurs actualEnds (triangles (2 * n) T) (gateExtension θ) W ∧
    0 < flux (gateExtension θ) 0 W

/-- The finite family of actual complete walls which occur with positive
left flux under at least one assignment to the valid matching gates. -/
noncomputable def positiveWalls (n T : ℕ) : Finset (Finset (Edge (2 * n) T)) :=
  (inventory (2 * n) T).powerset.filter
    (fun W => ∃ θ : GateIndex n T → Bool, PositiveOccurs θ W)

noncomputable def canonicalSpin (n T : ℕ) (W : Finset (Edge (2 * n) T)) :
    GateIndex n T → Bool :=
  if h : ∃ θ : GateIndex n T → Bool, PositiveOccurs θ W then Classical.choose h
  else fun _ => false

theorem positiveWalls_subset_inventory {n T : ℕ} {W : Finset (Edge (2 * n) T)}
    (hW : W ∈ positiveWalls n T) : W ⊆ inventory (2 * n) T :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1

theorem canonicalSpin_spec {n T : ℕ} {W : Finset (Edge (2 * n) T)}
    (hW : W ∈ positiveWalls n T) : PositiveOccurs (canonicalSpin n T W) W := by
  have h := (Finset.mem_filter.mp hW).2
  simpa only [canonicalSpin, dif_pos h] using Classical.choose_spec h

noncomputable def gateCylinder {n T : ℕ} (W : Finset (Edge (2 * n) T)) :
    Finset (GateIndex n T → Bool) :=
  spinCylinder (gateEndpoints W) (canonicalSpin n T W)

/-- Exact equality of the geometrically defined positive occurrence event
and a cylinder on the physical finite gate-spin inventory. -/
theorem positive_occurs_iff_mem_gateCylinder {n T : ℕ}
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ positiveWalls n T)
    (θ : GateIndex n T → Bool) :
    PositiveOccurs θ W ↔ θ ∈ gateCylinder W := by
  have hcanon := canonicalSpin_spec hW
  have hsub := positiveWalls_subset_inventory hW
  have heq := agreesOnWall_iff_gate_endpoints (canonicalSpin n T W) θ W hsub
  change PositiveOccurs θ W ↔
    θ ∈ spinCylinder (gateEndpoints W) (canonicalSpin n T W)
  simp only [spinCylinder, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hθ
    exact heq.mp (positive_flux_determines_endpoint_spins _ _ W
      hcanon.1 hθ.1 hcanon.2 hθ.2)
  · intro hθ
    have hagree := heq.mpr hθ
    refine ⟨occurs_stable_under_free_spins actualEnds (triangles (2 * n) T)
      (fun _ ht => actual_triangles_genuine ht) _ _ W hcanon.1 hagree, ?_⟩
    rw [flux_eq_of_agreesOnWall _ _ W hagree]
    exact hcanon.2

/-- Every assignment to the actual finite gate coordinates belongs to one
of the canonical positive-wall cylinders. The boundary conditions are built
into `gateExtension`, and coverage follows from concrete signed incidence. -/
theorem positive_gate_cylinders_cover {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) :
    (positiveWalls n T).biUnion gateCylinder = Finset.univ := by
  classical
  apply Finset.eq_univ_iff_forall.mpr
  intro θ
  obtain ⟨W, hocc, hsub, hp, _, _⟩ := temporal_positive_component_exists
    (by omega : 4 ≤ 2 * n) hT (by omega : (2 * n) % 2 = 0) (gateExtension θ)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hW : W ∈ positiveWalls n T :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, θ, hocc, hp⟩
  exact Finset.mem_biUnion.mpr
    ⟨W, hW, (positive_occurs_iff_mem_gateCylinder hW θ).mp ⟨hocc, hp⟩⟩

/-- Nonempty intersections of the actual canonical gate cylinders imply
compatibility of whole components under one common physical spin assignment. -/
theorem intersecting_gate_cylinders_compatible {n T : ℕ}
    (J : Finset (Finset (Edge (2 * n) T))) (hJ : J ⊆ positiveWalls n T)
    (hinter : ∃ θ, ∀ W ∈ J, θ ∈ gateCylinder W) :
    compatible actualEnds (triangles (2 * n) T) J := by
  obtain ⟨θ, hθ⟩ := hinter
  exact ⟨gateExtension θ, fun W hW =>
    ((positive_occurs_iff_mem_gateCylinder (hJ hW) θ).mpr (hθ W hW)).1⟩

/-- The full, boundary-conditioned physical spin expansion is exactly its
finite inclusion-exclusion sum over canonical positive-wall cylinders.
There is no residual uncovered-spin term. -/
theorem full_gate_spin_inclusion_exclusion {n T : ℕ}
    (hn : 2 ≤ n) (hT : 2 ≤ T) {Y : Type*} [AddCommGroup Y]
    (X : (GateIndex n T → Bool) → Y) :
    (∑ θ, X θ) =
      ∑ J : (positiveWalls n T).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.val.card + 1) •
          ∑ θ ∈ J.val.inf' (Finset.mem_filter.mp J.property).2 gateCylinder, X θ := by
  have h := Finset.inclusion_exclusion_sum_biUnion (positiveWalls n T) gateCylinder X
  rw [positive_gate_cylinders_cover hn hT] at h
  exact h

/-- The canonical family is a subfamily of the independently counted actual
left-anchored complete components, grouped by physical crossing number. -/
theorem positiveWalls_mem_temporalWalls {n T : ℕ} {W : Finset (Edge (2 * n) T)}
    (hW : W ∈ positiveWalls n T) :
    W ∈ temporalWalls (2 * n) T (physicalCrossings W).card := by
  have hc := canonicalSpin_spec hW
  obtain ⟨a, ha, hl, _⟩ := positive_flux_anchor (gateExtension (canonicalSpin n T W)) W hc.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (positiveWalls_subset_inventory hW),
    rfl, gateExtension (canonicalSpin n T W), (fun _ _ => rfl), (fun _ _ => rfl),
    hc.1, a, ha, hl⟩

theorem positiveWalls_capacity {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ positiveWalls n T) :
    2 * n ≤ (physicalCrossings W).card := by
  have hc := canonicalSpin_spec hW
  exact positive_component_capacity (by omega) hT (by omega)
    (gateExtension (canonicalSpin n T W)) (fun _ _ => rfl) (fun _ _ => rfl) W hc.1 hc.2

theorem positiveWalls_minusGateVertices_le_three_real {n T : ℕ}
    {W : Finset (Edge (2 * n) T)} (hW : W ∈ positiveWalls n T) :
    (minusGateVertices (gateExtension (canonicalSpin n T W)) W).card ≤
      3 * (physicalCrossings W).card :=
  minusGateVertices_card_le_three_real _ (fun _ _ => rfl) (fun _ _ => rfl) W
    (canonicalSpin_spec hW).1 (positiveWalls_subset_inventory hW)

theorem positiveWalls_count {n T : ℕ} (r : ℕ) :
    ((positiveWalls n T).filter (fun W => (physicalCrossings W).card = r)).card ≤
      (leftAnchors (2 * n) T).card * (8 ^ r - 1) := by
  apply (Finset.card_le_card ?_).trans (temporal_wall_count r)
  intro W hW
  have hm := Finset.mem_filter.mp hW
  simpa only [hm.2] using positiveWalls_mem_temporalWalls hm.1

end Research.BrickworkCylinders
