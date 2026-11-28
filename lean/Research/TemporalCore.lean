import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic.Linarith

/-!
# Actual contour components and erasure-first multiwall resummation

Local contour adjacency is constructed from spin-mixed primal edges sharing
a declared triangle. A wall occurrence means an entire connected component
of this adjacency relation. Compatibility means simultaneous occurrence in
one spin assignment; disjoint crossed edges are derived, never assumed.

The erasure law is an explicit finite product of Bernoulli probabilities.
All masks are summed exactly before compatible wall families are relaxed.
The resulting finite product bound implies the exponential resummation.

Sources: circuit module 08_temporal_multiwall.tex, compatible disjointness and
the averaging step preceding sc:temporalerror; module05's effective erasures.
Planar signed coverage, geometric identification of the positive left-to-right
anchor orientation, the quantum protected-cut norm, and the all-size geometric
counting bounds are separate obligations. The local oriented cylinder
characterization is proved from genuine triangle incidence below.
-/

namespace Research.TemporalCore

open scoped BigOperators

variable {V E : Type*}

def mixed (ends : E → V × V) (σ : V → Bool) (e : E) : Prop :=
  σ (ends e).1 ≠ σ (ends e).2

/-- The two mixed sides of a genuine triangle are linked by its interface
segment. The definition also makes sense for general finite incidence data. -/
def triangleAdjacent (ends : E → V × V) (triangles : Finset (Finset E))
    (σ : V → Bool) (e f : E) : Prop :=
  e ≠ f ∧ mixed ends σ e ∧ mixed ends σ f ∧
    ∃ t ∈ triangles, e ∈ t ∧ f ∈ t

/-- Occurrence requires the whole connected component, not a freely chosen
subpath. This is precisely what prevents compatible walls sharing segments. -/
def occurs (ends : E → V × V) (triangles : Finset (Finset E))
    (σ : V → Bool) (W : Finset E) : Prop :=
  ∃ e, mixed ends σ e ∧ ∀ f,
    f ∈ W ↔ Relation.EqvGen (triangleAdjacent ends triangles σ) e f

def compatible (ends : E → V × V) (triangles : Finset (Finset E))
    (J : Finset (Finset E)) : Prop :=
  ∃ σ : V → Bool, ∀ W ∈ J, occurs ends triangles σ W

def incident (ends : E → V × V) (e : E) (v : V) : Prop :=
  v = (ends e).1 ∨ v = (ends e).2

def connects (ends : E → V × V) (e : E) (u v : V) : Prop :=
  ends e = (u, v) ∨ ends e = (v, u)

/-- Concrete local 3-cycle incidence, allowing either storage orientation for
each undirected primal edge. It contains no contour or cylinder conclusion. -/
def GenuineTriangle [DecidableEq E] (ends : E → V × V) (t : Finset E) : Prop :=
  ∃ u v w a b c, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ t = {a, b, c} ∧
    connects ends a u v ∧ connects ends b v w ∧ connects ends c w u

def agreesOnWall (ends : E → V × V) (W : Finset E) (σ₀ σ : V → Bool) : Prop :=
  ∀ e ∈ W, ∀ v, incident ends e v → σ v = σ₀ v

theorem mixed_iff_of_connects (ends : E → V × V) (σ : V → Bool)
    {e : E} {u v : V} (h : connects ends e u v) :
    mixed ends σ e ↔ σ u ≠ σ v := by
  rcases h with h | h
  · simp [mixed, h]
  · simp [mixed, h, ne_comm]

theorem incident_iff_of_connects (ends : E → V × V)
    {e : E} {u v x : V} (h : connects ends e u v) :
    incident ends e x ↔ x = u ∨ x = v := by
  rcases h with h | h
  · simp [incident, h]
  · simp [incident, h, or_comm]

/-- In a genuine triangle containing a mixed edge, every vertex belongs to
some mixed edge of that same triangle. This local fact fixes all triangle
spins once the endpoints of its contour edges are prescribed. -/
theorem triangle_endpoints_covered [DecidableEq E]
    (ends : E → V × V) (σ : V → Bool) {t : Finset E}
    (ht : GenuineTriangle ends t) {e f : E} (he : e ∈ t) (hf : f ∈ t)
    (hm : mixed ends σ e) {x : V} (hx : incident ends f x) :
    ∃ g ∈ t, mixed ends σ g ∧ incident ends g x := by
  rcases ht with ⟨u, v, w, a, b, c, _, _, _, rfl, ha, hb, hc⟩
  have hmix : σ u ≠ σ v ∨ σ v ≠ σ w ∨ σ w ≠ σ u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ((mixed_iff_of_connects ends σ ha).mp hm)
    · exact Or.inr (Or.inl ((mixed_iff_of_connects ends σ hb).mp hm))
    · exact Or.inr (Or.inr ((mixed_iff_of_connects ends σ hc).mp hm))
  have hu : ∃ g ∈ ({a, b, c} : Finset E), mixed ends σ g ∧ incident ends g u := by
    by_cases huv : σ u = σ v
    · by_cases hwu : σ w = σ u
      · simp [huv, hwu] at hmix
      · exact ⟨c, by simp, (mixed_iff_of_connects ends σ hc).mpr hwu,
          (incident_iff_of_connects ends hc).mpr (Or.inr rfl)⟩
    · exact ⟨a, by simp, (mixed_iff_of_connects ends σ ha).mpr huv,
        (incident_iff_of_connects ends ha).mpr (Or.inl rfl)⟩
  have hv : ∃ g ∈ ({a, b, c} : Finset E), mixed ends σ g ∧ incident ends g v := by
    by_cases hvw : σ v = σ w
    · by_cases huv : σ u = σ v
      · simp [huv, hvw] at hmix
      · exact ⟨a, by simp, (mixed_iff_of_connects ends σ ha).mpr huv,
          (incident_iff_of_connects ends ha).mpr (Or.inr rfl)⟩
    · exact ⟨b, by simp, (mixed_iff_of_connects ends σ hb).mpr hvw,
        (incident_iff_of_connects ends hb).mpr (Or.inl rfl)⟩
  have hw : ∃ g ∈ ({a, b, c} : Finset E), mixed ends σ g ∧ incident ends g w := by
    by_cases hwu : σ w = σ u
    · by_cases hvw : σ v = σ w
      · simp [hwu, hvw] at hmix
      · exact ⟨b, by simp, (mixed_iff_of_connects ends σ hb).mpr hvw,
          (incident_iff_of_connects ends hb).mpr (Or.inr rfl)⟩
    · exact ⟨c, by simp, (mixed_iff_of_connects ends σ hc).mpr hwu,
        (incident_iff_of_connects ends hc).mpr (Or.inl rfl)⟩
  have hx' : x = u ∨ x = v ∨ x = w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · rcases (incident_iff_of_connects ends ha).mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr ((incident_iff_of_connects ends hb).mp hx)
    · rcases (incident_iff_of_connects ends hc).mp hx with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  rcases hx' with rfl | rfl | rfl
  · exact hu
  · exact hv
  · exact hw

/-- Changing arbitrary spins outside the primal endpoints of a complete wall
preserves that entire contour component. This derives the local cylinder
stability from actual triangle incidence, not from an assumed cylinder law. -/
theorem occurs_stable_under_free_spins [DecidableEq E]
    (ends : E → V × V) (triangles : Finset (Finset E))
    (htri : ∀ t ∈ triangles, GenuineTriangle ends t)
    (σ₀ σ : V → Bool) (W : Finset E)
    (hW : occurs ends triangles σ₀ W) (hagree : agreesOnWall ends W σ₀ σ) :
    occurs ends triangles σ W := by
  rcases hW with ⟨a, haMixed, ha⟩
  have haW : a ∈ W := (ha a).mpr (Relation.EqvGen.refl a)
  have hmixed {e : E} (he : e ∈ W) : mixed ends σ e ↔ mixed ends σ₀ e := by
    unfold mixed
    rw [hagree e he _ (Or.inl rfl), hagree e he _ (Or.inr rfl)]
  have hstay {e f : E} (he : e ∈ W)
      (h : Relation.EqvGen (triangleAdjacent ends triangles σ₀) e f) : f ∈ W :=
    (ha f).mpr (Relation.EqvGen.trans _ _ _ ((ha e).mp he) h)
  have hold {e f : E} (he : e ∈ W) (h : triangleAdjacent ends triangles σ₀ e f) :
      triangleAdjacent ends triangles σ e f := by
    have hf := hstay he (Relation.EqvGen.rel _ _ h)
    exact ⟨h.1, (hmixed he).mpr h.2.1, (hmixed hf).mpr h.2.2.1, h.2.2.2⟩
  have hnew {e f : E} (he : e ∈ W) (h : triangleAdjacent ends triangles σ e f) : f ∈ W := by
    rcases h with ⟨hne, hem, hfm, t, ht, het, hft⟩
    have he0 := (hmixed he).mp hem
    have hfixed : ∀ x, incident ends f x → σ x = σ₀ x := by
      intro x hx
      obtain ⟨g, hgt, hgm, hgx⟩ :=
        triangle_endpoints_covered ends σ₀ (htri t ht) het hft he0 hx
      have hgW : g ∈ W := by
        by_cases hge : g = e
        · simpa only [hge] using he
        · exact hstay he (Relation.EqvGen.rel _ _
            ⟨Ne.symm hge, he0, hgm, t, ht, het, hgt⟩)
      exact hagree g hgW x hgx
    have hf0 : mixed ends σ₀ f := by
      unfold mixed at hfm ⊢
      rw [hfixed _ (Or.inl rfl), hfixed _ (Or.inr rfl)] at hfm
      exact hfm
    exact hstay he (Relation.EqvGen.rel _ _ ⟨hne, he0, hf0, t, ht, het, hft⟩)
  have hclosed {e f : E} (h : triangleAdjacent ends triangles σ e f) : e ∈ W ↔ f ∈ W := by
    constructor
    · exact fun he => hnew he h
    · intro hf
      rcases h with ⟨hne, hem, hfm, t, ht, het, hft⟩
      exact hnew hf ⟨Ne.symm hne, hfm, hem, t, ht, hft, het⟩
  have hclosedGen {e f : E}
      (h : Relation.EqvGen (triangleAdjacent ends triangles σ) e f) : e ∈ W ↔ f ∈ W := by
    induction h with
    | rel e f h => exact hclosed h
    | refl e => exact Iff.rfl
    | symm e f _ ih => exact ih.symm
    | trans e f g _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have htransport {e f : E}
      (h : Relation.EqvGen (triangleAdjacent ends triangles σ₀) e f) :
      e ∈ W → Relation.EqvGen (triangleAdjacent ends triangles σ) e f := by
    induction h with
    | rel e f h => exact fun he => Relation.EqvGen.rel _ _ (hold he h)
    | refl e => exact fun _ => Relation.EqvGen.refl e
    | symm e f h ih =>
      intro hf
      exact Relation.EqvGen.symm _ _ (ih (hstay hf (Relation.EqvGen.symm _ _ h)))
    | trans e f g h₁ h₂ ih₁ ih₂ =>
      intro he
      exact Relation.EqvGen.trans _ _ _ (ih₁ he) (ih₂ (hstay he h₁))
  refine ⟨a, (hmixed haW).mpr haMixed, ?_⟩
  intro f
  constructor
  · exact fun hf => htransport ((ha f).mp hf) haW
  · exact fun h => (hclosedGen h).mp haW

/-- Every pair of sides of a genuine triangle shares a primal vertex. -/
theorem triangle_edges_share_vertex [DecidableEq E]
    (ends : E → V × V) {t : Finset E} (ht : GenuineTriangle ends t)
    {e f : E} (he : e ∈ t) (hf : f ∈ t) :
    ∃ x, incident ends e x ∧ incident ends f x := by
  rcases ht with ⟨u, v, w, a, b, c, _, _, _, rfl, ha, hb, hc⟩
  have au := (incident_iff_of_connects ends ha).mpr (Or.inl rfl)
  have av := (incident_iff_of_connects ends ha).mpr (Or.inr rfl)
  have bv := (incident_iff_of_connects ends hb).mpr (Or.inl rfl)
  have bw := (incident_iff_of_connects ends hb).mpr (Or.inr rfl)
  have cw := (incident_iff_of_connects ends hc).mpr (Or.inl rfl)
  have cu := (incident_iff_of_connects ends hc).mpr (Or.inr rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  · exact ⟨u, au, au⟩
  · exact ⟨v, av, bv⟩
  · exact ⟨u, au, cu⟩
  · exact ⟨v, bv, av⟩
  · exact ⟨v, bv, bv⟩
  · exact ⟨w, bw, cw⟩
  · exact ⟨u, cu, au⟩
  · exact ⟨w, cw, bw⟩
  · exact ⟨w, cw, cw⟩

/-- On a mixed Boolean edge, one endpoint sign determines the other. -/
theorem mixed_edge_orientation_determines_signs
    (ends : E → V × V) (σ₀ σ : V → Bool) (e : E)
    (h₀ : mixed ends σ₀ e) (h : mixed ends σ e)
    {x : V} (hx : incident ends e x) (heq : σ x = σ₀ x) :
    ∀ y, incident ends e y → σ y = σ₀ y := by
  unfold mixed at h₀ h
  rcases hx with rfl | rfl
  · have heq' : σ (ends e).2 = σ₀ (ends e).2 := by
      calc
        σ (ends e).2 = !(σ (ends e).1) := Bool.eq_not_of_ne (Ne.symm h)
        _ = !(σ₀ (ends e).1) := congrArg Bool.not heq
        _ = σ₀ (ends e).2 := (Bool.eq_not_of_ne (Ne.symm h₀)).symm
    intro y hy
    rcases hy with rfl | rfl
    · exact heq
    · exact heq'
  · have heq' : σ (ends e).1 = σ₀ (ends e).1 := by
      calc
        σ (ends e).1 = !(σ (ends e).2) := Bool.eq_not_of_ne h
        _ = !(σ₀ (ends e).2) := congrArg Bool.not heq
        _ = σ₀ (ends e).1 := (Bool.eq_not_of_ne h₀).symm
    intro y hy
    rcases hy with rfl | rfl
    · exact heq'
    · exact heq

/-- Every edge in an occurring complete component is mixed. -/
theorem occurring_component_edges_mixed
    (ends : E → V × V) (triangles : Finset (Finset E)) (σ : V → Bool)
    {W : Finset E} (hW : occurs ends triangles σ W) :
    ∀ e ∈ W, mixed ends σ e := by
  rcases hW with ⟨a, ham, ha⟩
  have hinvariant {e f : E}
      (h : Relation.EqvGen (triangleAdjacent ends triangles σ) e f) :
      mixed ends σ e ↔ mixed ends σ f := by
    induction h with
    | rel e f h => exact ⟨fun _ => h.2.2.1, fun _ => h.2.1⟩
    | refl e => exact Iff.rfl
    | symm e f _ ih => exact ih.symm
    | trans e f g _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact fun e he => (hinvariant ((ha e).mp he)).mp ham

/-- Two assignments containing the same complete component have all endpoint
signs fixed once a single anchor endpoint agrees. This proves the necessary
direction of the oriented cylinder property by actual contour connectivity. -/
theorem component_orientation_determines_endpoint_spins [DecidableEq E]
    (ends : E → V × V) (triangles : Finset (Finset E))
    (htri : ∀ t ∈ triangles, GenuineTriangle ends t)
    (σ₀ σ : V → Bool) (W : Finset E)
    (hW₀ : occurs ends triangles σ₀ W) (hW : occurs ends triangles σ W)
    (a : E) (haW : a ∈ W) (x : V) (hax : incident ends a x)
    (hx : σ x = σ₀ x) : agreesOnWall ends W σ₀ σ := by
  have hm₀ := occurring_component_edges_mixed ends triangles σ₀ hW₀
  have hm := occurring_component_edges_mixed ends triangles σ hW
  rcases hW₀ with ⟨root, _, hroot⟩
  let P : E → Prop := fun e => ∀ y, incident ends e y → σ y = σ₀ y
  have hstay {e f : E} (he : e ∈ W)
      (h : Relation.EqvGen (triangleAdjacent ends triangles σ₀) e f) : f ∈ W :=
    (hroot f).mpr (Relation.EqvGen.trans _ _ _ ((hroot e).mp he) h)
  have hstep {e f : E} (he : e ∈ W)
      (h : triangleAdjacent ends triangles σ₀ e f) : P e → P f := by
    intro hPe
    have hf := hstay he (Relation.EqvGen.rel _ _ h)
    rcases h.2.2.2 with ⟨t, ht, het, hft⟩
    obtain ⟨y, hey, hfy⟩ := triangle_edges_share_vertex ends (htri t ht) het hft
    exact mixed_edge_orientation_determines_signs ends σ₀ σ f (hm₀ f hf) (hm f hf)
      hfy (hPe y hey)
  have hpropagate {e f : E}
      (h : Relation.EqvGen (triangleAdjacent ends triangles σ₀) e f) :
      e ∈ W → (P e ↔ P f) := by
    induction h with
    | rel e f h =>
      intro he
      have hf := hstay he (Relation.EqvGen.rel _ _ h)
      refine ⟨hstep he h, ?_⟩
      rcases h with ⟨hne, hem, hfm, t, ht, het, hft⟩
      exact hstep hf ⟨Ne.symm hne, hfm, hem, t, ht, hft, het⟩
    | refl e => exact fun _ => Iff.rfl
    | symm e f h ih =>
      intro hf
      exact (ih (hstay hf (Relation.EqvGen.symm _ _ h))).symm
    | trans e f g h₁ h₂ ih₁ ih₂ =>
      intro he
      exact (ih₁ he).trans (ih₂ (hstay he h₁))
  have hPa : P a := mixed_edge_orientation_determines_signs ends σ₀ σ a
    (hm₀ a haW) (hm a haW) hax hx
  intro e he
  have hae : Relation.EqvGen (triangleAdjacent ends triangles σ₀) a e :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ((hroot a).mp haW))
      ((hroot e).mp he)
  exact (hpropagate hae haW).mp hPa

/-- Orientation adds only the sign at one anchor endpoint, not all wall-spin
prescriptions. The complete endpoint cylinder is derived from this definition. -/
def orientedOccurs (ends : E → V × V) (triangles : Finset (Finset E))
    (anchor : V) (sign : Bool) (σ : V → Bool) (W : Finset E) : Prop :=
  occurs ends triangles σ W ∧ σ anchor = sign

theorem oriented_occurs_iff_agreesOnWall [DecidableEq E]
    (ends : E → V × V) (triangles : Finset (Finset E))
    (htri : ∀ t ∈ triangles, GenuineTriangle ends t)
    (σ₀ : V → Bool) (W : Finset E) (hW₀ : occurs ends triangles σ₀ W)
    (a : E) (haW : a ∈ W) (x : V) (hax : incident ends a x) (σ : V → Bool) :
    orientedOccurs ends triangles x (σ₀ x) σ W ↔ agreesOnWall ends W σ₀ σ := by
  constructor
  · rintro ⟨hW, hx⟩
    exact component_orientation_determines_endpoint_spins ends triangles htri σ₀ σ W
      hW₀ hW a haW x hax hx
  · intro hagree
    exact ⟨occurs_stable_under_free_spins ends triangles htri σ₀ σ W hW₀ hagree,
      hagree a haW x hax⟩

/-- Two distinct complete components in one actual spin assignment have no
crossed edge in common. No geometric disjointness hypothesis is used. -/
theorem occurring_components_disjoint [DecidableEq E]
    (ends : E → V × V) (triangles : Finset (Finset E)) (σ : V → Bool)
    {W Z : Finset E} (hW : occurs ends triangles σ W)
    (hZ : occurs ends triangles σ Z) (hne : W ≠ Z) : Disjoint W Z := by
  rcases hW with ⟨a, _, ha⟩
  rcases hZ with ⟨b, _, hb⟩
  apply Finset.disjoint_left.mpr
  intro e heW heZ
  apply hne
  have hab : Relation.EqvGen (triangleAdjacent ends triangles σ) a b :=
    Relation.EqvGen.trans _ _ _ ((ha e).mp heW)
      (Relation.EqvGen.symm _ _ ((hb e).mp heZ))
  ext f
  constructor
  · intro hf
    exact (hb f).mpr (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hab) ((ha f).mp hf))
  · intro hf
    exact (ha f).mpr (Relation.EqvGen.trans _ _ _ hab ((hb f).mp hf))

/-- In a compatible family the selected real-edge sets are pairwise disjoint,
including when different walls share same-sign primal vertices. -/
theorem compatible_real_edges_disjoint [DecidableEq E]
    (ends : E → V × V) (triangles : Finset (Finset E)) (realEdges : Finset E)
    {J : Finset (Finset E)} (hJ : compatible ends triangles J) :
    Set.PairwiseDisjoint (↑J) (fun W => W ∩ realEdges) := by
  rcases hJ with ⟨σ, hσ⟩
  intro W hW Z hZ hne
  exact (occurring_components_disjoint ends triangles σ (hσ W hW) (hσ Z hZ) hne).mono
    Finset.inter_subset_left Finset.inter_subset_left

variable [Fintype E] [DecidableEq E]

/-- `true` means erased; this is the actual independent Bernoulli mass on the
full finite mask space. Reference bonds are represented by `p e = 0`. -/
def maskMass (p : E → ℝ) (η : E → Bool) : ℝ :=
  ∏ e, if η e then p e else 1 - p e

/-- The factor is one on an erased edge and `t = q^(-1/2)` on a surviving edge. -/
def survivalFactor (t : ℝ) (η : E → Bool) (S : Finset E) : ℝ :=
  ∏ e ∈ S, if η e then 1 else t

omit [Fintype E] [DecidableEq E] in
theorem survivalFactor_eq_power_of_surviving_count (t : ℝ) (η : E → Bool) (S : Finset E) :
    survivalFactor t η S = t ^ (S.filter (fun e => η e = false)).card := by
  rw [survivalFactor, Finset.prod_ite]
  simp

omit [DecidableEq E] in
theorem maskMass_nonneg (p : E → ℝ) (hp0 : ∀ e, 0 ≤ p e)
    (hp1 : ∀ e, p e ≤ 1) (η : E → Bool) : 0 ≤ maskMass p η := by
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact hp0 e
  · exact sub_nonneg.mpr (hp1 e)

/-- Exact finite independence calculation. Neither Jensen nor an expectation
of an exponential appears in this identity. -/
theorem independent_erasure_exact (p : E → ℝ) (t : ℝ) (S : Finset E) :
    (∑ η : E → Bool, maskMass p η * survivalFactor t η S) =
      ∏ e ∈ S, (p e + (1 - p e) * t) := by
  have hext (η : E → Bool) : survivalFactor t η S =
      ∏ e, if e ∈ S then (if η e then 1 else t) else 1 := by
    simp [survivalFactor]
  simp_rw [hext]
  simp only [maskMass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun e (b : Bool) => (if b then p e else 1 - p e) *
    (if e ∈ S then (if b then 1 else t) else 1))]
  calc
    (∏ e, ∑ b : Bool, (if b then p e else 1 - p e) *
        (if e ∈ S then (if b then 1 else t) else 1)) =
        ∏ e, if e ∈ S then (p e + (1 - p e) * t) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ S <;> simp [he]
    _ = ∏ e ∈ S, (p e + (1 - p e) * t) := by simp

theorem maskMass_sum_one (p : E → ℝ) : (∑ η : E → Bool, maskMass p η) = 1 := by
  simpa [survivalFactor] using independent_erasure_exact p 1 (∅ : Finset E)

/-- Exact factorization over a simultaneously occurring family, derived from
actual component disjointness and the finite Bernoulli law. -/
theorem compatible_family_erasure_exact
    (ends : E → V × V) (triangles : Finset (Finset E)) (realEdges : Finset E)
    (p : E → ℝ) (t : ℝ) (a : Finset E → ℝ) {J : Finset (Finset E)}
    (hJ : compatible ends triangles J) :
    (∑ η : E → Bool, maskMass p η *
      ∏ W ∈ J, (a W * survivalFactor t η (W ∩ realEdges))) =
      ∏ W ∈ J, (a W * ∏ e ∈ W ∩ realEdges, (p e + (1 - p e) * t)) := by
  have hdis := compatible_real_edges_disjoint ends triangles realEdges hJ
  have hfactor (η : E → Bool) :
      (∏ W ∈ J, survivalFactor t η (W ∩ realEdges)) =
        survivalFactor t η (J.biUnion (fun W => W ∩ realEdges)) := by
    exact (Finset.prod_biUnion hdis).symm
  simp_rw [Finset.prod_mul_distrib, hfactor]
  calc
    (∑ η : E → Bool, maskMass p η * ((∏ W ∈ J, a W) *
        survivalFactor t η (J.biUnion (fun W => W ∩ realEdges)))) =
        (∏ W ∈ J, a W) * (∑ η : E → Bool, maskMass p η *
          survivalFactor t η (J.biUnion (fun W => W ∩ realEdges))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro η _
      exact mul_left_comm _ _ _
    _ = (∏ W ∈ J, a W) *
        ∏ e ∈ J.biUnion (fun W => W ∩ realEdges), (p e + (1 - p e) * t) := by
      rw [independent_erasure_exact]
    _ = (∏ W ∈ J, a W) *
        ∏ W ∈ J, ∏ e ∈ W ∩ realEdges, (p e + (1 - p e) * t) := by
      rw [Finset.prod_biUnion hdis]

/-- Exactly the nonempty compatible subfamilies of the supplied finite wall
catalogue. Membership is decided from actual simultaneous component occurrence. -/
noncomputable def compatibleFamilies (ends : E → V × V)
    (triangles : Finset (Finset E)) (Γ : Finset (Finset E)) : Finset (Finset (Finset E)) := by
  classical
  exact Γ.powerset.filter (fun J => J.Nonempty ∧ compatible ends triangles J)

omit [Fintype E] [DecidableEq E] in
/-- The finite-subset resummation is bounded by a product before any exponential
estimate. This avoids ordered-tuple factorial bookkeeping entirely. -/
theorem nonempty_family_sum_le_exp {α : Type*} [DecidableEq α]
    (Γ : Finset α) (F : Finset (Finset α)) (c : α → ℝ)
    (hF : F ⊆ Γ.powerset.erase ∅) (hc : ∀ W ∈ Γ, 0 ≤ c W) :
    (∑ J ∈ F, ∏ W ∈ J, c W) ≤ Real.exp (∑ W ∈ Γ, c W) - 1 := by
  have hle : (∑ J ∈ F, ∏ W ∈ J, c W) ≤
      ∑ J ∈ Γ.powerset.erase ∅, ∏ W ∈ J, c W := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hF
    intro J hJ _
    exact Finset.prod_nonneg fun W hW =>
      hc W ((Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)) hW)
  have hsplit : (∑ J ∈ Γ.powerset.erase ∅, ∏ W ∈ J, c W) + 1 =
      ∏ W ∈ Γ, (1 + c W) := by
    have h := Finset.sum_erase_add Γ.powerset (fun J => ∏ W ∈ J, c W)
      (by simp : (∅ : Finset α) ∈ Γ.powerset)
    simpa only [Finset.prod_empty, ← Finset.prod_one_add] using h
  apply (le_sub_iff_add_le).mpr
  calc
    (∑ J ∈ F, ∏ W ∈ J, c W) + 1 ≤
        (∑ J ∈ Γ.powerset.erase ∅, ∏ W ∈ J, c W) + 1 := add_le_add_right hle 1
    _ = ∏ W ∈ Γ, (1 + c W) := hsplit
    _ ≤ ∏ W ∈ Γ, Real.exp (c W) := by
      apply Finset.prod_le_prod
      · exact fun W hW => add_nonneg zero_le_one (hc W hW)
      · intro W _
        simpa only [add_comm] using Real.add_one_le_exp (c W)
    _ = Real.exp (∑ W ∈ Γ, c W) := (Real.exp_sum Γ c).symm

/-- The decisive erasure-first resummation. The left side is the actual finite
Bernoulli average of the sum over compatible component families. Disjointness
comes from the contour definition; expectation is taken before compatibility
is dropped. The conclusion is `exp(sum of individual averaged weights)-1`. -/
theorem averaged_compatible_sum_le_exp
    (ends : E → V × V) (triangles : Finset (Finset E)) (realEdges : Finset E)
    (Γ : Finset (Finset E)) (p : E → ℝ) (t : ℝ) (a : Finset E → ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (ht : 0 ≤ t)
    (ha : ∀ W ∈ Γ, 0 ≤ a W) :
    (∑ η : E → Bool, maskMass p η *
      ∑ J ∈ compatibleFamilies ends triangles Γ,
        ∏ W ∈ J, (a W * survivalFactor t η (W ∩ realEdges))) ≤
      Real.exp (∑ W ∈ Γ, a W *
        ∏ e ∈ W ∩ realEdges, (p e + (1 - p e) * t)) - 1 := by
  classical
  let c : Finset E → ℝ := fun W => a W *
    ∏ e ∈ W ∩ realEdges, (p e + (1 - p e) * t)
  have hc : ∀ W ∈ Γ, 0 ≤ c W := by
    intro W hW
    exact mul_nonneg (ha W hW) (Finset.prod_nonneg fun e _ =>
      add_nonneg (hp0 e) (mul_nonneg (sub_nonneg.mpr (hp1 e)) ht))
  have hF : compatibleFamilies ends triangles Γ ⊆ Γ.powerset.erase ∅ := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hsub, hne, _⟩
    exact Finset.mem_erase.mpr ⟨hne.ne_empty, hsub⟩
  have havg : (∑ η : E → Bool, maskMass p η *
      ∑ J ∈ compatibleFamilies ends triangles Γ,
        ∏ W ∈ J, (a W * survivalFactor t η (W ∩ realEdges))) =
      ∑ J ∈ compatibleFamilies ends triangles Γ, ∏ W ∈ J, c W := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J hJ
    exact compatible_family_erasure_exact ends triangles realEdges p t a
      (Finset.mem_filter.mp hJ).2.2
  rw [havg]
  exact nonempty_family_sum_le_exp Γ (compatibleFamilies ends triangles Γ) c hF hc

/-- Uniform erasure domination in the manuscript's form. With `t=q^(-1/2)`
and `pmax=2p`, the exponent uses `a(W) * τ^(number of crossed real edges)`.
Never-erased reference edges are included by assigning them probability zero. -/
theorem averaged_compatible_sum_le_uniform_exp
    (ends : E → V × V) (triangles : Finset (Finset E)) (realEdges : Finset E)
    (Γ : Finset (Finset E)) (p : E → ℝ) (t pmax : ℝ) (a : Finset E → ℝ)
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (hpm : ∀ e, p e ≤ pmax)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : ∀ W ∈ Γ, 0 ≤ a W) :
    (∑ η : E → Bool, maskMass p η *
      ∑ J ∈ compatibleFamilies ends triangles Γ,
        ∏ W ∈ J, (a W * survivalFactor t η (W ∩ realEdges))) ≤
      Real.exp (∑ W ∈ Γ, a W * (pmax + (1 - pmax) * t) ^ (W ∩ realEdges).card) - 1 := by
  apply (averaged_compatible_sum_le_exp ends triangles realEdges Γ p t a hp0 hp1 ht0 ha).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro W hW
  apply mul_le_mul_of_nonneg_left _ (ha W hW)
  calc
    (∏ e ∈ W ∩ realEdges, (p e + (1 - p e) * t)) ≤
        ∏ _e ∈ W ∩ realEdges, (pmax + (1 - pmax) * t) := by
      apply Finset.prod_le_prod
      · exact fun e _ => add_nonneg (hp0 e) (mul_nonneg (sub_nonneg.mpr (hp1 e)) ht0)
      · intro e _
        have h := mul_nonneg (sub_nonneg.mpr (hpm e)) (sub_nonneg.mpr ht1)
        nlinarith
    _ = (pmax + (1 - pmax) * t) ^ (W ∩ realEdges).card := by simp

/-- The concrete primal endpoints on which a wall prescribes spins. -/
def wallEndpoints [DecidableEq V] (ends : E → V × V) (W : Finset E) : Finset V :=
  W.biUnion (fun e => {(ends e).1, (ends e).2})

omit [Fintype E] [DecidableEq E] in
theorem agreesOnWall_iff_endpoints [DecidableEq V]
    (ends : E → V × V) (W : Finset E) (σ₀ σ : V → Bool) :
    agreesOnWall ends W σ₀ σ ↔ ∀ v ∈ wallEndpoints ends W, σ v = σ₀ v := by
  constructor
  · intro h v hv
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hv⟩
    exact h e he v (by simpa only [Finset.mem_insert, Finset.mem_singleton, incident] using hv)
  · intro h e he v hv
    apply h v
    exact Finset.mem_biUnion.mpr ⟨e, he,
      by simpa only [Finset.mem_insert, Finset.mem_singleton, incident] using hv⟩

/-- An actual finite cylinder of Boolean assignments with prescribed values. -/
def spinCylinder {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (σ₀ : I → Bool) : Finset (I → Bool) :=
  Finset.univ.filter (fun σ => ∀ v ∈ S, σ v = σ₀ v)

omit [Fintype E] in
/-- Exact oriented occurrence is exactly the endpoint cylinder. Since the
equivalence is pointwise, it also remains exact after imposing any fixed
boundary-spin restriction on both sides. -/
theorem oriented_occurs_iff_mem_endpoint_cylinder [Fintype V] [DecidableEq V]
    (ends : E → V × V) (triangles : Finset (Finset E))
    (htri : ∀ t ∈ triangles, GenuineTriangle ends t)
    (σ₀ : V → Bool) (W : Finset E) (hW₀ : occurs ends triangles σ₀ W)
    (a : E) (haW : a ∈ W) (x : V) (hax : incident ends a x) (σ : V → Bool) :
    orientedOccurs ends triangles x (σ₀ x) σ W ↔
      σ ∈ spinCylinder (wallEndpoints ends W) σ₀ := by
  rw [oriented_occurs_iff_agreesOnWall ends triangles htri σ₀ W hW₀ a haW x hax σ,
    agreesOnWall_iff_endpoints]
  simp only [spinCylinder, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype E] in
/-- Every assignment in the endpoint cylinder really contains the original
complete component. The other spins have no hidden constraints. -/
theorem endpoint_cylinder_forces_component [Fintype V] [DecidableEq V]
    (ends : E → V × V) (triangles : Finset (Finset E))
    (htri : ∀ t ∈ triangles, GenuineTriangle ends t)
    (σ₀ : V → Bool) (W : Finset E) (hW : occurs ends triangles σ₀ W)
    {σ : V → Bool} (hσ : σ ∈ spinCylinder (wallEndpoints ends W) σ₀) :
    occurs ends triangles σ W := by
  exact occurs_stable_under_free_spins ends triangles htri σ₀ σ W hW
    ((agreesOnWall_iff_endpoints ends W σ₀ σ).mpr (Finset.mem_filter.mp hσ).2)

omit [Fintype E] in
/-- A nonempty intersection of the actual endpoint cylinders gives compatible
complete components, so the erasure resummation applies to every nonzero
inclusion-exclusion family. -/
theorem intersecting_endpoint_cylinders_compatible [Fintype V] [DecidableEq V]
    (ends : E → V × V) (triangles : Finset (Finset E))
    (htri : ∀ t ∈ triangles, GenuineTriangle ends t)
    (J : Finset (Finset E)) (σ₀ : Finset E → V → Bool)
    (hW : ∀ W ∈ J, occurs ends triangles (σ₀ W) W)
    (hinter : ∃ σ, ∀ W ∈ J, σ ∈ spinCylinder (wallEndpoints ends W) (σ₀ W)) :
    compatible ends triangles J := by
  rcases hinter with ⟨σ, hσ⟩
  exact ⟨σ, fun W hmem => endpoint_cylinder_forces_component ends triangles htri
    (σ₀ W) W (hW W hmem) (hσ W hmem)⟩

omit [Fintype E] [DecidableEq E] in
/-- Exact recombination of all free spins for an arbitrary operator-valued
multilinear map. Prescribed sites stay fixed; each free site receives the sum
of its two local maps. This is the algebraic `Θ + D = T` cylinder expansion. -/
theorem cylinder_multilinear_recombination
    {I K Y : Type*} [Fintype I] [DecidableEq I] [Semiring K]
    {X : I → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module K (X i)]
    [AddCommMonoid Y] [Module K Y]
    (F : MultilinearMap K X Y) (localMap : ∀ i, Bool → X i)
    (S : Finset I) (σ₀ : I → Bool) :
    (∑ σ ∈ spinCylinder S σ₀, F (fun i => localMap i (σ i))) =
      F (fun i => if i ∈ S then localMap i (σ₀ i)
        else localMap i false + localMap i true) := by
  let allowed : I → Finset Bool := fun i => if i ∈ S then {σ₀ i} else Finset.univ
  have hallowed : Fintype.piFinset allowed = spinCylinder S σ₀ := by
    ext σ
    simp only [Fintype.mem_piFinset, spinCylinder, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi
      simpa [allowed, hi] using h i
    · intro h i
      by_cases hi : i ∈ S
      · simpa [allowed, hi] using h i hi
      · simp [allowed, hi]
  have hexpand := F.map_sum_finset localMap allowed
  rw [hallowed] at hexpand
  rw [← hexpand]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [allowed, hi, add_comm]

omit [Fintype E] [DecidableEq E] in
/-- Exact inclusion-exclusion for the part of the spin expansion covered by
the concrete endpoint cylinders, for arbitrary additive operator terms.
There is no positivity assumption. Identifying the covered set with every
boundary-conditioned spin assignment is the remaining signed-coverage step. -/
theorem covered_spin_inclusion_exclusion
    [Fintype V] [DecidableEq V] {Y : Type*} [AddCommGroup Y]
    (ends : E → V × V) (Γ : Finset (Finset E))
    (σ₀ : Finset E → V → Bool) (X : (V → Bool) → Y) :
    (∑ σ ∈ Γ.biUnion (fun W => spinCylinder (wallEndpoints ends W) (σ₀ W)), X σ) =
      ∑ J : Γ.powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.val.card + 1) •
          ∑ σ ∈ J.val.inf' (Finset.mem_filter.mp J.property).2
            (fun W => spinCylinder (wallEndpoints ends W) (σ₀ W)), X σ := by
  exact Finset.inclusion_exclusion_sum_biUnion Γ
    (fun W => spinCylinder (wallEndpoints ends W) (σ₀ W)) X

end Research.TemporalCore
