import Research.ContourCoverage
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find

/-!
# Complete finite components with an endpoint are simple paths

This finite argument converts the degree bounds of the actual fan complex
into a path representation. No path or component classification is assumed.
-/

namespace Research.AnchoredPaths

attribute [local instance] Classical.propDecidable

variable {E : Type*} [DecidableEq E]

structure Path (r : E → E → Prop) (W : Finset E) (a : E) (n : ℕ) where
  vertex : Fin (n + 1) → E
  injective : Function.Injective vertex
  start : vertex 0 = a
  inside : ∀ i, vertex i ∈ W
  adjacent : ∀ i : Fin n, r (vertex i.castSucc) (vertex i.succ)

omit [DecidableEq E] in
private theorem path_card_le {r : E → E → Prop} {W : Finset E} {a : E} {n : ℕ}
    (p : Path r W a n) : n + 1 ≤ W.card := by
  have h := Fintype.card_le_of_injective
    (fun i : Fin (n + 1) => (⟨p.vertex i, p.inside i⟩ : W))
    (fun i j hij => p.injective (congrArg Subtype.val hij))
  simpa using h

private theorem degree_one {r : E → E → Prop} {W : Finset E} {v b c : E}
    (hdeg : (W.filter (r v)).card ≤ 1) (hb : b ∈ W) (hc : c ∈ W)
    (hrb : r v b) (hrc : r v c) : b = c := by
  by_contra hbc
  have hsub : ({b, c} : Finset E) ⊆ W.filter (r v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hb, hrb⟩
    · exact Finset.mem_filter.mpr ⟨hc, hrc⟩
  have hh := Finset.card_le_card hsub
  have hc2 : ({b, c} : Finset E).card = 2 := by simp [hbc]
  rw [hc2] at hh
  omega

private theorem degree_two {r : E → E → Prop} {W : Finset E} {v b c y : E}
    (hdeg : (W.filter (r v)).card ≤ 2) (hb : b ∈ W) (hc : c ∈ W)
    (hy : y ∈ W) (hbc : b ≠ c) (hrb : r v b) (hrc : r v c)
    (hry : r v y) : y = b ∨ y = c := by
  by_contra hn
  push_neg at hn
  have hsub : ({y, b, c} : Finset E) ⊆ W.filter (r v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hy, hry⟩
    · exact Finset.mem_filter.mpr ⟨hb, hrb⟩
    · exact Finset.mem_filter.mpr ⟨hc, hrc⟩
  have hh := Finset.card_le_card hsub
  have hc3 : ({y, b, c} : Finset E).card = 3 := by simp [hn.1, hn.2, hbc]
  rw [hc3] at hh
  omega

private def extend {r : E → E → Prop} {W : Finset E} {a y : E} {n : ℕ}
    (p : Path r W a n) (hy : y ∈ W) (hnew : y ∉ Set.range p.vertex)
    (hstep : r (p.vertex (Fin.last n)) y) : Path r W a (n + 1) where
  vertex := Fin.snoc p.vertex y
  injective := Fin.snoc_injective_of_injective p.injective hnew
  start := by simpa using p.start
  inside := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hy
    · simpa using p.inside j
  adjacent := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hstep
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using p.adjacent j

/-- An entire finite connected component, with degree at most two and an
anchor of degree at most one, has an injective traversal beginning at the
anchor and visiting every vertex. -/
theorem component_path (r : E → E → Prop) (hsymm : Symmetric r)
    (W : Finset E) (a : E) (ha : a ∈ W)
    (hclosed : ∀ x ∈ W, ∀ y, r x y → y ∈ W)
    (hconn : ∀ x ∈ W, Relation.EqvGen r a x)
    (hdeg : ∀ x ∈ W, (W.filter (r x)).card ≤ 2)
    (hanchor : (W.filter (r a)).card ≤ 1) :
    ∃ n, ∃ p : Path r W a n, ∀ x, x ∈ W ↔ x ∈ Set.range p.vertex := by
  classical
  let P : ℕ → Prop := fun n => Nonempty (Path r W a n)
  have hzero : P 0 := ⟨{
    vertex := fun _ => a
    injective := fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega)
    start := rfl
    inside := fun _ => ha
    adjacent := fun i => Fin.elim0 i }⟩
  let n := Nat.findGreatest P W.card
  obtain ⟨p⟩ := Nat.findGreatest_spec (Nat.zero_le W.card) hzero
  change Path r W a n at p
  have hmax : ∀ m, Nonempty (Path r W a m) → m ≤ n := by
    intro m hm
    exact Nat.le_findGreatest (by have hh := path_card_le hm.some; omega) hm
  have hvisited : ∀ x ∈ Set.range p.vertex, ∀ y, r x y → y ∈ Set.range p.vertex := by
    rintro x ⟨i, rfl⟩ y hxy
    have hy : y ∈ W := hclosed _ (p.inside i) y hxy
    by_contra hnew
    have hlast : i = Fin.last n := by
      apply Fin.ext
      by_contra hnot
      have hi : i.val < n := by have := i.isLt; simp only [Fin.val_last] at hnot; omega
      let next : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      have hnext : r (p.vertex i) (p.vertex next) := p.adjacent ⟨i.val, hi⟩
      by_cases hiz : i.val = 0
      · have hi0 : i = 0 := Fin.ext hiz
        have hxa : p.vertex i = a := by simpa [hi0] using p.start
        have heq := degree_one hanchor (p.inside next) hy
          (by simpa only [hxa] using hnext) (by simpa only [hxa] using hxy)
        exact hnew ⟨next, heq⟩
      · let prev : Fin (n + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hprev0 : r (p.vertex prev) (p.vertex i) := by
          have hh := p.adjacent ⟨i.val - 1, by omega⟩
          convert hh using 1; congr 1; apply Fin.ext; simp; omega
        have hne : p.vertex prev ≠ p.vertex next := by
          intro heq
          have hh := congrArg Fin.val (p.injective heq)
          simp only [prev, next] at hh
          omega
        rcases degree_two (hdeg _ (p.inside i)) (p.inside prev) (p.inside next)
          hy hne (hsymm hprev0) hnext hxy with heq | heq
        · exact hnew ⟨prev, heq.symm⟩
        · exact hnew ⟨next, heq.symm⟩
    have hext := extend p hy hnew (by simpa [hlast] using hxy)
    have hm := hmax (n + 1) ⟨hext⟩
    omega
  have hiff : ∀ {x y}, Relation.EqvGen r x y →
      (x ∈ Set.range p.vertex ↔ y ∈ Set.range p.vertex) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨fun hx => hvisited x hx y h,
        fun hy => hvisited y hy x (hsymm h)⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨n, p, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact (hiff (hconn x hx)).mp ⟨0, p.start⟩
  · rintro ⟨i, rfl⟩
    exact p.inside i

/-- The path representation as a list, suitable for an injective finite
continuation-word encoding in geometric path counting. -/
theorem component_path_list (r : E → E → Prop) (hsymm : Symmetric r)
    (W : Finset E) (a : E) (ha : a ∈ W)
    (hclosed : ∀ x ∈ W, ∀ y, r x y → y ∈ W)
    (hconn : ∀ x ∈ W, Relation.EqvGen r a x)
    (hdeg : ∀ x ∈ W, (W.filter (r x)).card ≤ 2)
    (hanchor : (W.filter (r a)).card ≤ 1) :
    ∃ l : List E, l.Nodup ∧ l.IsChain r ∧ l.head? = some a ∧
      l.toFinset = W ∧ l.length = W.card := by
  classical
  obtain ⟨n, p, hcover⟩ := component_path r hsymm W a ha hclosed hconn hdeg hanchor
  have hn : (List.ofFn p.vertex).Nodup := List.nodup_ofFn.mpr p.injective
  have hs : (List.ofFn p.vertex).toFinset = W := by
    ext x
    simpa only [List.mem_toFinset, List.mem_ofFn, Set.mem_range] using (hcover x).symm
  refine ⟨List.ofFn p.vertex, hn, ?_, ?_, hs, ?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i < n := by simp only [List.length_ofFn] at hi; omega
    simpa only [List.getElem_ofFn] using p.adjacent ⟨i, hi'⟩
  · simp [List.ofFn_succ, p.start]
  · simpa only [hs] using (List.toFinset_card_of_nodup hn).symm

/-- A degree-one vertex on an injective path can only be one of its two
endpoints. This counts actual boundary ports without a planar premise. -/
theorem degree_one_vertex_endpoint {r : E → E → Prop} (hsymm : Symmetric r)
    {W : Finset E} {a : E} {n : ℕ} (p : Path r W a n) (i : Fin (n + 1))
    (hdeg : (W.filter (r (p.vertex i))).card ≤ 1) : i = 0 ∨ i = Fin.last n := by
  by_cases hi0 : i.val = 0
  · exact Or.inl (Fin.ext hi0)
  by_cases hin : i.val = n
  · exact Or.inr (Fin.ext hin)
  exfalso
  have hsmall : i.val < n := by have := i.isLt; omega
  let prev : Fin (n + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
  let next : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have hnext : r (p.vertex i) (p.vertex next) := p.adjacent ⟨i.val, hsmall⟩
  have hprev : r (p.vertex prev) (p.vertex i) := by
    have hh := p.adjacent ⟨i.val - 1, by omega⟩
    convert hh using 1; congr 1; apply Fin.ext; simp; omega
  have heq := degree_one hdeg (p.inside prev) (p.inside next) (hsymm hprev) hnext
  have hv := congrArg Fin.val (p.injective heq)
  change i.val - 1 = i.val + 1 at hv
  omega

/-- Any selected degree-one boundary vertices of a complete injective
traversal form a set of size at most two. -/
theorem degree_one_subset_card_le_two {r : E → E → Prop} (hsymm : Symmetric r)
    {W : Finset E} {a : E} {n : ℕ} (p : Path r W a n)
    (hcover : ∀ x, x ∈ W ↔ x ∈ Set.range p.vertex) (S : Finset E) (hS : S ⊆ W)
    (hdeg : ∀ x ∈ S, (W.filter (r x)).card ≤ 1) : S.card ≤ 2 := by
  have hsub : S ⊆ {p.vertex 0, p.vertex (Fin.last n)} := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hcover x).mp (hS hx)
    rcases degree_one_vertex_endpoint hsymm p i (hdeg _ hx) with hi | hi
    · simp [hi]
    · simp [hi]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end Research.AnchoredPaths
