import Research.ContourStokes

/-!
# Finite component flux decomposition and positive crossing extraction

The actual finite edge inventory is partitioned by the equivalence closure
of mixed triangle adjacency. Every catalogued set is proved to be an entire
component in the ambient edge type, even when that type is infinite.
Positive total boundary flux therefore forces a positive-flux component.
-/

namespace Research.ContourCoverage

attribute [local instance] Classical.propDecidable

open scoped BigOperators
open Research.TemporalCore

variable {V E : Type*} [DecidableEq E]

noncomputable def componentWithin (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool) (a : E) : Finset E := by
  classical
  exact support.filter (Relation.EqvGen (triangleAdjacent ends triangles σ) a)

noncomputable def componentCatalogue (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool) : Finset (Finset E) := by
  classical
  exact (support.filter (mixed ends σ)).image (componentWithin support ends triangles σ)

omit [DecidableEq E] in
theorem componentWithin_subset (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool) (a : E) :
    componentWithin support ends triangles σ a ⊆ support := Finset.filter_subset _ _

omit [DecidableEq E] in
private theorem support_closed (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) {a b : E}
    (h : Relation.EqvGen (triangleAdjacent ends triangles σ) a b) :
    a ∈ support ↔ b ∈ support := by
  induction h with
  | rel a b h =>
    obtain ⟨_, _, _, t, ht, hat, hbt⟩ := h
    exact iff_of_true (htri t ht hat) (htri t ht hbt)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [DecidableEq E] in
theorem componentWithin_occurs (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) {a : E}
    (ha : a ∈ support) (ham : mixed ends σ a) :
    occurs ends triangles σ (componentWithin support ends triangles σ a) := by
  classical
  refine ⟨a, ham, fun b => ?_⟩
  constructor
  · exact fun hb => (Finset.mem_filter.mp hb).2
  · intro hb
    exact Finset.mem_filter.mpr ⟨(support_closed support ends triangles σ htri hb).mp ha, hb⟩

theorem catalogue_occurs (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) {W : Finset E}
    (hW : W ∈ componentCatalogue support ends triangles σ) : occurs ends triangles σ W := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
  exact componentWithin_occurs support ends triangles σ htri
    (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2

theorem catalogue_subset (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool) {W : Finset E}
    (hW : W ∈ componentCatalogue support ends triangles σ) : W ⊆ support := by
  classical
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hW
  exact componentWithin_subset support ends triangles σ a

/-- The component catalog exhausts precisely the mixed edges in the actual
finite inventory. Every element is an ambient complete component. -/
theorem catalogue_covers_mixed (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) :
    (componentCatalogue support ends triangles σ).biUnion id =
      support.filter (mixed ends σ) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨W, hW, heW⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_filter.mpr
      ⟨catalogue_subset support ends triangles σ hW heW,
        occurring_component_edges_mixed ends triangles σ
          (catalogue_occurs support ends triangles σ htri hW) e heW⟩
  · intro he
    have heW : e ∈ componentWithin support ends triangles σ e :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, Relation.EqvGen.refl e⟩
    exact Finset.mem_biUnion.mpr ⟨componentWithin support ends triangles σ e,
      Finset.mem_image.mpr ⟨e, he, rfl⟩, heW⟩

/-- Exact total-flux decomposition over disjoint actual components. -/
theorem component_flux_sum (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) (flux : E → ℤ)
    (hzero : ∀ e ∈ support, ¬ mixed ends σ e → flux e = 0) :
    (∑ W ∈ componentCatalogue support ends triangles σ, ∑ e ∈ W, flux e) =
      ∑ e ∈ support, flux e := by
  classical
  have hdis : Set.PairwiseDisjoint
      (↑(componentCatalogue support ends triangles σ) : Set (Finset E))
        (fun W : Finset E => W) := by
    intro W hW Z hZ hne
    exact occurring_components_disjoint ends triangles σ
      (catalogue_occurs support ends triangles σ htri hW)
      (catalogue_occurs support ends triangles σ htri hZ) hne
  calc
    _ = ∑ e ∈ (componentCatalogue support ends triangles σ).biUnion id, flux e :=
      (Finset.sum_biUnion hdis).symm
    _ = ∑ e ∈ support.filter (mixed ends σ), flux e := by
      rw [catalogue_covers_mixed support ends triangles σ htri]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro e he he'
      exact hzero e he (fun hm => he' (Finset.mem_filter.mpr ⟨he, hm⟩))

theorem exists_positive_flux_component (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) (flux : E → ℤ)
    (hzero : ∀ e ∈ support, ¬ mixed ends σ e → flux e = 0)
    (htotal : 0 < ∑ e ∈ support, flux e) :
    ∃ W : Finset E, occurs ends triangles σ W ∧ W ⊆ support ∧
      0 < ∑ e ∈ W, flux e := by
  classical
  have hex : ∃ W ∈ componentCatalogue support ends triangles σ, 0 < ∑ e ∈ W, flux e := by
    by_contra hn
    have hnonpos : (∑ W ∈ componentCatalogue support ends triangles σ,
        ∑ e ∈ W, flux e) ≤ 0 := by
      apply Finset.sum_nonpos
      intro W hW
      exact le_of_not_gt (fun hp => hn ⟨W, hW, hp⟩)
    rw [component_flux_sum support ends triangles σ htri flux hzero] at hnonpos
    exact (not_lt.mpr hnonpos) htotal
  obtain ⟨W, hW, hp⟩ := hex
  exact ⟨W, catalogue_occurs support ends triangles σ htri hW,
    catalogue_subset support ends triangles σ hW, hp⟩

/-- A positive total left flux and proved componentwise conservation force
a component with positive flux at both boundaries. No crossing-existence
or planar-separation premise appears. -/
theorem exists_balanced_positive_component (support : Finset E) (ends : E → V × V)
    (triangles : Finset (Finset E)) (σ : V → Bool)
    (htri : ∀ t ∈ triangles, t ⊆ support) (left right : E → ℤ)
    (hzero : ∀ e ∈ support, ¬ mixed ends σ e → left e = 0)
    (htotal : 0 < ∑ e ∈ support, left e)
    (hbalance : ∀ W, occurs ends triangles σ W →
      (∑ e ∈ W, left e) = ∑ e ∈ W, right e) :
    ∃ W : Finset E, occurs ends triangles σ W ∧ W ⊆ support ∧
      (0 < ∑ e ∈ W, left e) ∧ (0 < ∑ e ∈ W, right e) := by
  obtain ⟨W, hW, hsub, hp⟩ :=
    exists_positive_flux_component support ends triangles σ htri left hzero htotal
  exact ⟨W, hW, hsub, hp, by rw [← hbalance W hW]; exact hp⟩

end Research.ContourCoverage
