import Research.TemporalCore

/-!
# Discrete Stokes identity on each complete contour component

The ambient edge type need not be finite. Each face has a finite boundary,
and the finite incidence sum is restricted to one actual mixed component.
This is the algebraic step needed to turn a concrete oriented face inventory
into boundary flux conservation without a planar separation premise.
-/

namespace Research.ContourStokes

open scoped BigOperators
open Research.TemporalCore

variable {V E F : Type*} [DecidableEq E]

def spinGradient (ends : E → V × V) (σ : V → Bool) (e : E) : ℤ :=
  (if σ (ends e).2 then 1 else 0) - (if σ (ends e).1 then 1 else 0)

omit [DecidableEq E] in
theorem spinGradient_eq_zero_iff (ends : E → V × V) (σ : V → Bool) (e : E) :
    spinGradient ends σ e = 0 ↔ ¬ mixed ends σ e := by
  cases h₁ : σ (ends e).1 <;> cases h₂ : σ (ends e).2 <;>
    simp [spinGradient, mixed, h₁, h₂]

/-- All mixed sides of a face touching a complete component belong to that
same component. This uses actual adjacency, not a separation hypothesis. -/
theorem same_triangle_stays_in_component
    (ends : E → V × V) (triangles : Finset (Finset E)) (σ : V → Bool)
    {W t : Finset E} (hW : occurs ends triangles σ W) (ht : t ∈ triangles)
    {e f : E} (heW : e ∈ W) (het : e ∈ t) (hft : f ∈ t)
    (hfm : mixed ends σ f) : f ∈ W := by
  have hem := occurring_component_edges_mixed ends triangles σ hW e heW
  by_cases hef : e = f
  · simpa only [← hef] using heW
  · rcases hW with ⟨a, _, ha⟩
    exact (ha f).mpr (Relation.EqvGen.trans _ _ _ ((ha e).mp heW)
      (Relation.EqvGen.rel _ _ ⟨hef, hem, hfm, t, ht, het, hft⟩))

/-- Restricting an oriented face-cycle sum to a whole mixed component
preserves its zero value. The statement works in an infinite edge universe. -/
theorem restricted_face_cycle_zero
    (ends : E → V × V) (triangles : Finset (Finset E)) (σ : V → Bool)
    {W t : Finset E} (hW : occurs ends triangles σ W) (ht : t ∈ triangles)
    (d : E → ℤ) (hsupport : ∀ e, e ∉ t → d e = 0)
    (hcycle : (∑ e ∈ t, d e * spinGradient ends σ e) = 0) :
    (∑ e ∈ W, d e * spinGradient ends σ e) = 0 := by
  classical
  have hrestrict : (∑ e ∈ W, d e * spinGradient ends σ e) =
      ∑ e ∈ W ∩ t, d e * spinGradient ends σ e := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro e heW he
    have het : e ∉ t := fun het => he (Finset.mem_inter.mpr ⟨heW, het⟩)
    rw [hsupport e het, zero_mul]
  rw [hrestrict]
  by_cases hinter : (W ∩ t).Nonempty
  · obtain ⟨a, ha⟩ := hinter
    have hfull : (∑ e ∈ W ∩ t, d e * spinGradient ends σ e) =
        ∑ e ∈ t, d e * spinGradient ends σ e := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro e het he
      have heW : e ∉ W := fun heW => he (Finset.mem_inter.mpr ⟨heW, het⟩)
      have hem : ¬ mixed ends σ e := fun hm => heW
        (same_triangle_stays_in_component ends triangles σ hW ht
          (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2 het hm)
      rw [(spinGradient_eq_zero_iff ends σ e).mpr hem, mul_zero]
    exact hfull.trans hcycle
  · simp [Finset.not_nonempty_iff_eq_empty.mp hinter]

/-- Componentwise discrete Stokes: all internal face incidences cancel
before any boundary orientation or left-to-right coverage is invoked. -/
theorem component_stokes [Fintype F]
    (ends : E → V × V) (tri : F → Finset E) (σ : V → Bool)
    (d : F → E → ℤ) (hsupport : ∀ f e, e ∉ tri f → d f e = 0)
    (hcycle : ∀ f, (∑ e ∈ tri f, d f e * spinGradient ends σ e) = 0)
    {W : Finset E} (hW : occurs ends (Finset.univ.image tri) σ W) :
    (∑ e ∈ W, (∑ f, d f e) * spinGradient ends σ e) = 0 := by
  classical
  calc
    _ = ∑ f, ∑ e ∈ W, d f e * spinGradient ends σ e := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      exact restricted_face_cycle_zero ends (Finset.univ.image tri) σ hW
        (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩)
        (d f) (hsupport f) (hcycle f)

end Research.ContourStokes
