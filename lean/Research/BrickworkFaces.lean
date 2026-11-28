import Research.BrickworkGeometry
import Mathlib.Tactic.FinCases

/-!
# The temporal face inventory and a per-component capacity obstruction

The nine face kinds are the manuscript's bulk, two side, bottom triangle,
bottom pentagon, top triangle, top pentagon and two endpoint quadrilaterals.
Every face has a physical site-gap index. Its real sides have site labels
equal to that gap or its successor. Fan diagonals retain the same gap.

This yields an all-size capacity theorem for each complete left-to-right
component: omitting one physical site would disconnect its two boundary
edges. No global Jordan curve or assumption that the wall is an edge cut
is used in that argument. Existence/signed coverage of such components is
a separate, explicitly unproved global obligation.
-/

namespace Research.BrickworkFaces

open Research.BrickworkMasks Research.BrickworkGeometry Research.TemporalCore

structure FaceIndex (L T : ℕ) where
  kind : Fin 9
  time : Fin T
  site : Fin L
  deriving DecidableEq, Fintype

def admissible {L T : ℕ} (f : FaceIndex L T) : Prop :=
  4 ≤ L ∧ 2 ≤ T ∧ L % 2 = 0 ∧
    match f.kind.val with
    | 0 => f.time.val + 2 < T ∧ 0 < f.site.val ∧ f.site.val + 2 < L ∧
        f.site.val % 2 = f.time.val % 2
    | 1 => f.time.val % 2 = 0 ∧ f.time.val + 2 < T ∧ f.site.val = 0
    | 2 => f.time.val % 2 = 0 ∧ f.time.val + 2 < T ∧ f.site.val = L - 2
    | 3 => f.time.val = 0 ∧ f.site.val % 2 = 0 ∧ f.site.val + 1 < L
    | 4 => f.time.val = 0 ∧ f.site.val % 2 = 0 ∧ f.site.val + 3 < L
    | 5 => f.time.val + 1 = T ∧ f.site.val % 2 = f.time.val % 2 ∧ f.site.val + 1 < L
    | 6 => f.time.val + 1 = T ∧ f.site.val % 2 = f.time.val % 2 ∧ f.site.val + 3 < L
    | 7 => f.time.val + 1 = T ∧ f.time.val % 2 = 1 ∧ f.site.val = 0
    | _ => f.time.val + 1 = T ∧ f.time.val % 2 = 1 ∧ f.site.val = L - 2

noncomputable instance {L T : ℕ} (f : FaceIndex L T) : Decidable (admissible f) :=
  Classical.propDecidable _

abbrev Face (L T : ℕ) := {f : FaceIndex L T // admissible f}

def gap {L T : ℕ} (f : Face L T) : ℕ :=
  match f.val.kind.val with
  | 0 => f.val.site.val
  | 1 => 0
  | 2 => L - 2
  | 3 => f.val.site.val
  | 4 => f.val.site.val + 1
  | 5 => f.val.site.val
  | 6 => f.val.site.val + 1
  | 7 => 0
  | _ => L - 2

inductive Bond where
  | arrival : ℕ → ℕ → Bond
  | terminal : ℕ → Bond
  | bottom : ℕ → Bond
  | top : ℕ → Bond
  deriving DecidableEq

inductive Edge (L T : ℕ) where
  | original : Bond → Edge L T
  | diagonal : Face L T → ℕ → Edge L T
  deriving DecidableEq

/-- Cyclic original-edge lists in exactly the manuscript's nine face cases.
Arrival times are zero based; terminal edges are the output intervals. -/
def boundary {L T : ℕ} (f : Face L T) : List (Edge L T) :=
  let t := f.val.time.val
  let j := f.val.site.val
  let a := fun t i => Edge.original (Bond.arrival t i)
  let o := fun i => Edge.original (Bond.terminal i)
  let b := fun i => Edge.original (Bond.bottom i)
  let p := fun i => Edge.original (Bond.top i)
  match f.val.kind.val with
  | 0 => [a (t + 1) j, a (t + 2) j, a (t + 2) (j + 1), a (t + 1) (j + 1)]
  | 1 => [a (t + 1) 1, a (t + 2) 1, a (t + 2) 0]
  | 2 => [a (t + 1) (L - 2), a (t + 2) (L - 2), a (t + 2) (L - 1)]
  | 3 => [b j, a 0 (j + 1), a 0 j]
  | 4 => [a 0 (j + 1), b (j + 1), a 0 (j + 2), a 1 (j + 2), a 1 (j + 1)]
  | 5 => [o j, p j, o (j + 1)]
  | 6 => [o (j + 1), p (j + 1), o (j + 2), a t (j + 2), a t (j + 1)]
  | 7 => [o 0, p 0, o 1, a t 1]
  | _ => [o (L - 1), p (L - 2), o (L - 2), a t (L - 2)]

def Fits {L T : ℕ} (g : ℕ) : Edge L T → Prop
  | .original (.arrival _ i) => i = g ∨ i = g + 1
  | .original (.terminal i) => i = g ∨ i = g + 1
  | .original (.bottom i) => i = g
  | .original (.top i) => i = g
  | .diagonal f _ => gap f = g

theorem boundary_fits {L T : ℕ} (f : Face L T) :
    ∀ e ∈ boundary f, Fits (gap f) e := by
  rcases f with ⟨⟨k, t, j⟩, hf⟩
  have hL : 4 ≤ L := hf.1
  fin_cases k <;> simp [boundary, gap, Fits] <;> omega

theorem boundary_length {L T : ℕ} (f : Face L T) :
    3 ≤ (boundary f).length ∧ (boundary f).length ≤ 5 := by
  rcases f with ⟨⟨k, t, j⟩, hf⟩
  fin_cases k <;> simp [boundary]

def boundaryAt {L T : ℕ} (f : Face L T) (k : ℕ) : Edge L T :=
  (boundary f).getD k (.diagonal f 0)

theorem boundaryAt_fits {L T : ℕ} (f : Face L T) (k : ℕ) :
    Fits (gap f) (boundaryAt f k) := by
  unfold boundaryAt
  by_cases hk : k < (boundary f).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact boundary_fits f _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    rfl

/-- Standard fan from polygon vertex0: triangle k uses vertices
0,k+1,k+2. Internal diagonals are tagged by their original face. -/
noncomputable def fanTriangle {L T : ℕ} (f : Face L T) (k : ℕ) : Finset (Edge L T) := by
  classical
  exact {if k = 0 then boundaryAt f 0 else .diagonal f (k + 1),
    boundaryAt f (k + 1),
    if k + 3 = (boundary f).length then boundaryAt f ((boundary f).length - 1)
    else .diagonal f (k + 2)}

theorem fanTriangle_fits {L T : ℕ} (f : Face L T) (k : ℕ) :
    ∀ e ∈ fanTriangle f k, Fits (gap f) e := by
  classical
  intro e he
  simp only [fanTriangle, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · split_ifs
    · exact boundaryAt_fits f 0
    · rfl
  · exact boundaryAt_fits f (k + 1)
  · split_ifs
    · exact boundaryAt_fits f _
    · rfl

noncomputable def triangles (L T : ℕ) : Finset (Finset (Edge L T)) := by
  classical
  exact Finset.univ.biUnion fun f : Face L T =>
    ((Finset.univ : Finset (Fin 3)).filter (fun k => k.val + 2 < (boundary f).length)).image
      (fun k => fanTriangle f k.val)

theorem triangle_fits {L T : ℕ} {tri : Finset (Edge L T)} (ht : tri ∈ triangles L T) :
    ∃ g, ∀ e ∈ tri, Fits g e := by
  classical
  rcases Finset.mem_biUnion.mp ht with ⟨f, _, hk⟩
  rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
  exact ⟨gap f, fanTriangle_fits f k.val⟩

def realSite {L T : ℕ} : Edge L T → Option ℕ
  | .original (.arrival _ i) => some i
  | .original (.terminal i) => some i
  | _ => none

def side {L T : ℕ} (i : ℕ) : Edge L T → Prop
  | .original (.arrival _ j) => j < i
  | .original (.terminal j) => j < i
  | .original (.bottom j) => j < i
  | .original (.top j) => j < i
  | .diagonal f _ => gap f < i

/-- Omitting site i makes every edge of one face lie on the same side of
its identity wire route. This is the discrete separating obstruction. -/
theorem side_iff_of_fits {L T i g : ℕ} {e : Edge L T}
    (hf : Fits g e) (hi : realSite e ≠ some i) : side i e ↔ g < i := by
  cases e with
  | diagonal f k => simp only [Fits, side] at *; rw [hf]
  | original b =>
    cases b <;> simp only [Fits, side, realSite, ne_eq, Option.some.injEq] at * <;> omega

theorem component_side_constant {L T : ℕ} {V : Type*}
    (ends : Edge L T → V × V) (σ : V → Bool) (W : Finset (Edge L T))
    (hW : occurs ends (triangles L T) σ W) (i : ℕ)
    (havoid : ∀ e ∈ W, realSite e ≠ some i) {a b : Edge L T}
    (ha : a ∈ W) (hb : b ∈ W) : side i a ↔ side i b := by
  classical
  rcases hW with ⟨r, _, hr⟩
  have hstay {e f : Edge L T} (he : e ∈ W)
      (h : Relation.EqvGen (triangleAdjacent ends (triangles L T) σ) e f) : f ∈ W :=
    (hr f).mpr (Relation.EqvGen.trans _ _ _ ((hr e).mp he) h)
  have hs {e f : Edge L T} (he : e ∈ W)
      (h : triangleAdjacent ends (triangles L T) σ e f) : side i e ↔ side i f := by
    have hf := hstay he (Relation.EqvGen.rel _ _ h)
    rcases h with ⟨_, _, _, tri, ht, het, hft⟩
    obtain ⟨g, hg⟩ := triangle_fits ht
    exact (side_iff_of_fits (hg e het) (havoid e he)).trans
      (side_iff_of_fits (hg f hft) (havoid f hf)).symm
  have hp {e f : Edge L T}
      (h : Relation.EqvGen (triangleAdjacent ends (triangles L T) σ) e f) :
      e ∈ W → (side i e ↔ side i f) := by
    induction h with
    | rel e f h => exact fun he => hs he h
    | refl e => exact fun _ => Iff.rfl
    | symm e f h ih =>
      intro hf
      exact (ih (hstay hf (Relation.EqvGen.symm _ _ h))).symm
    | trans e f g h₁ h₂ ih₁ ih₂ =>
      intro he
      exact (ih₁ he).trans (ih₂ (hstay he h₁))
  exact hp (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ ((hr a).mp ha)) ((hr b).mp hb)) ha

theorem side_realSite {L T i j : ℕ} {e : Edge L T} (he : realSite e = some j) :
    side i e ↔ j < i := by
  cases e with
  | diagonal f k => simp [realSite] at he
  | original b => cases b <;> simp_all [realSite, side]

/-- A single complete left-to-right component in the concrete fan-face
inventory must cross each site, without asserting that it is a global cut. -/
theorem component_meets_every_site {L T : ℕ} {V : Type*}
    (ends : Edge L T → V × V) (σ : V → Bool) (W : Finset (Edge L T))
    (hW : occurs ends (triangles L T) σ W) {a b : Edge L T}
    (ha : a ∈ W) (hb : b ∈ W) (hl : realSite a = some 0)
    (hr : realSite b = some (L - 1)) {i : ℕ} (hi : i < L) :
    ∃ e ∈ W, realSite e = some i := by
  classical
  by_contra hn
  have hav : ∀ e ∈ W, realSite e ≠ some i := by
    intro e he hs
    exact hn ⟨e, he, hs⟩
  have hn0 : i ≠ 0 := by
    intro h0
    exact hav a ha (by rw [h0, hl])
  have hs := component_side_constant ends σ W hW i hav ha hb
  rw [side_realSite hl, side_realSite hr] at hs
  have := hs.mp (by omega : 0 < i)
  omega

noncomputable def realCrossings {L T : ℕ} (W : Finset (Edge L T)) : Finset (Edge L T) := by
  classical
  exact W.filter (fun e => (realSite e).isSome)

/-- Per-component temporal capacity r(W)≥L on the explicit all-size
temporal fan incidence. No assumed edge-cut identification or capacity
inequality appears among the hypotheses. -/
theorem temporal_component_capacity {L T : ℕ} {V : Type*}
    (ends : Edge L T → V × V) (σ : V → Bool) (W : Finset (Edge L T))
    (hW : occurs ends (triangles L T) σ W) {a b : Edge L T}
    (ha : a ∈ W) (hb : b ∈ W) (hl : realSite a = some 0)
    (hr : realSite b = some (L - 1)) : L ≤ (realCrossings W).card := by
  classical
  have hsub : Finset.range L ⊆ (realCrossings W).image (fun e => (realSite e).getD 0) := by
    intro i hi
    obtain ⟨e, he, hs⟩ := component_meets_every_site ends σ W hW ha hb hl hr
      (Finset.mem_range.mp hi)
    refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨he, by simp [hs]⟩
    · simp [hs]
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using hc

def bondValid (L T : ℕ) : Bond → Prop
  | .arrival t i => t < T ∧ i < L ∧ active L t i
  | .terminal i => i < L
  | .bottom i => i + 1 < L
  | .top i => i + 1 < L

def Valid {L T : ℕ} : Edge L T → Prop
  | .original b => bondValid L T b
  | .diagonal _ _ => True

/-- The concrete face inventory never introduces a nonphysical real bond.
All listed arrival times/sites are actual active slots of the circuit. -/
theorem boundary_valid {L T : ℕ} (f : Face L T) :
    ∀ e ∈ boundary f, Valid e := by
  rcases f with ⟨⟨k, t, j⟩, hf⟩
  fin_cases k <;> simp [admissible] at hf <;>
    simp [boundary, Valid, bondValid, active] <;> omega

theorem boundaryAt_valid {L T : ℕ} (f : Face L T) (k : ℕ) :
    Valid (boundaryAt f k) := by
  unfold boundaryAt
  by_cases hk : k < (boundary f).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact boundary_valid f _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    trivial

theorem fanTriangle_valid {L T : ℕ} (f : Face L T) (k : ℕ) :
    ∀ e ∈ fanTriangle f k, Valid e := by
  classical
  intro e he
  simp only [fanTriangle, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · split_ifs
    · exact boundaryAt_valid f 0
    · trivial
  · exact boundaryAt_valid f (k + 1)
  · split_ifs
    · exact boundaryAt_valid f _
    · trivial

theorem triangle_valid {L T : ℕ} {tri : Finset (Edge L T)} (ht : tri ∈ triangles L T) :
    ∀ e ∈ tri, Valid e := by
  classical
  rcases Finset.mem_biUnion.mp ht with ⟨f, _, hk⟩
  rcases Finset.mem_image.mp hk with ⟨k, _, rfl⟩
  exact fanTriangle_valid f k.val

def encodeRealEdge {L T : ℕ} : RealEdge L T → Edge L T
  | .inl w => .original (.arrival w.val.1.val w.val.2.val)
  | .inr i => .original (.terminal i.val)

theorem encodeRealEdge_site {L T : ℕ} (e : RealEdge L T) :
    realSite (encodeRealEdge e) = some (edgeSite e).val := by
  cases e <;> rfl

theorem encodeRealEdge_valid {L T : ℕ} (e : RealEdge L T) : Valid (encodeRealEdge e) := by
  cases e with
  | inl w => exact ⟨w.val.1.isLt, w.val.2.isLt, w.property⟩
  | inr i => exact i.isLt

theorem real_valid_decodes {L T i : ℕ} {e : Edge L T}
    (hv : Valid e) (hs : realSite e = some i) :
    ∃ w : RealEdge L T, encodeRealEdge w = e ∧ (edgeSite w).val = i := by
  cases e with
  | diagonal f k => simp [realSite] at hs
  | original b =>
    cases b with
    | arrival t j =>
      have hij : j = i := Option.some.inj hs
      rcases hv with ⟨ht, hj, ha⟩
      exact ⟨.inl ⟨(⟨t, ht⟩, ⟨j, hj⟩), ha⟩, rfl, hij⟩
    | terminal j =>
      have hij : j = i := Option.some.inj hs
      exact ⟨.inr ⟨j, hv⟩, rfl, hij⟩
    | bottom j => simp [realSite] at hs
    | top j => simp [realSite] at hs

theorem component_valid {L T : ℕ} {V : Type*}
    (ends : Edge L T → V × V) (σ : V → Bool) (W : Finset (Edge L T))
    (hW : occurs ends (triangles L T) σ W) {a : Edge L T}
    (ha : a ∈ W) (hva : Valid a) : ∀ e ∈ W, Valid e := by
  classical
  rcases hW with ⟨r, _, hr⟩
  have hp {u v : Edge L T}
      (h : Relation.EqvGen (triangleAdjacent ends (triangles L T) σ) u v) :
      Valid u ↔ Valid v := by
    induction h with
    | rel u v h =>
      rcases h with ⟨_, _, _, tri, ht, hu, hv⟩
      exact ⟨fun _ => triangle_valid ht v hv, fun _ => triangle_valid ht u hu⟩
    | refl u => exact Iff.rfl
    | symm u v h ih => exact ih.symm
    | trans u v w h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  intro e he
  exact (hp (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ ((hr a).mp ha)) ((hr e).mp he))).mp hva

noncomputable def physicalCrossings {L T : ℕ} (W : Finset (Edge L T)) : Finset (RealEdge L T) := by
  classical
  exact Finset.univ.filter (fun e => encodeRealEdge e ∈ W)

/-- The same per-component bound counts the exact physical wire inventory
used by BrickworkGeometry and by the original-to-effective mask law.
The two boundary anchors are actual circuit wires on sites0 andL−1. -/
theorem temporal_physical_component_capacity {L T : ℕ} {V : Type*}
    (ends : Edge L T → V × V) (σ : V → Bool) (W : Finset (Edge L T))
    (hW : occurs ends (triangles L T) σ W) (a b : RealEdge L T)
    (ha : encodeRealEdge a ∈ W) (hb : encodeRealEdge b ∈ W)
    (hl : (edgeSite a).val = 0) (hr : (edgeSite b).val = L - 1) :
    L ≤ (physicalCrossings W).card := by
  classical
  have hv := component_valid ends σ W hW ha (encodeRealEdge_valid a)
  have hla : realSite (encodeRealEdge a) = some 0 := by rw [encodeRealEdge_site, hl]
  have hrb : realSite (encodeRealEdge b) = some (L - 1) := by rw [encodeRealEdge_site, hr]
  have hsub : (Finset.univ : Finset (Fin L)) ⊆ (physicalCrossings W).image edgeSite := by
    intro i _
    obtain ⟨e, he, hsite⟩ := component_meets_every_site ends σ W hW ha hb hla hrb i.isLt
    obtain ⟨w, henc, hw⟩ := real_valid_decodes (hv e he) hsite
    refine Finset.mem_image.mpr ⟨w, ?_, Fin.ext hw⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [henc]; exact he⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using hc

end Research.BrickworkFaces
