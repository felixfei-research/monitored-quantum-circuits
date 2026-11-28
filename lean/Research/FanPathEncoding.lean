import Research.AnchoredPaths
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary coding of paths through a finite fan triangulation

Once a path enters a triangle, its exit has at most two choices. At an
edge incident to at most two triangles, the next triangle is fixed by the
previous one. This proves a binary code independent of the spin assignment.
-/

namespace Research.FanPathEncoding

attribute [local instance] Classical.propDecidable

open scoped BigOperators

variable {E F : Type*} [DecidableEq E] [DecidableEq F] [Fintype F]

noncomputable def incidents (sides : F → Finset E) (e : E) : Finset F :=
  Finset.univ.filter (fun f => e ∈ sides f)

omit [DecidableEq F] in
@[simp] theorem mem_incidents (sides : F → Finset E) (e : E) (f : F) :
    f ∈ incidents sides e ↔ e ∈ sides f := by simp [incidents]

noncomputable def sideEmbedding (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3) (f : F) (e : E) (he : e ∈ sides f) :
    (sides f).erase e ↪ Bool := by
  have hcard := Finset.card_erase_add_one he
  have hle : ((sides f).erase e).card ≤ 2 := by have := hthree f; omega
  exact (Function.Embedding.nonempty_of_card_le (by simpa using hle)).some

noncomputable def sideColor (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3) (f : F) (e y : E) : Bool :=
  if he : e ∈ sides f then
    if hy : y ∈ (sides f).erase e then sideEmbedding sides hthree f e he ⟨y, hy⟩
    else false
  else false

omit [DecidableEq F] [Fintype F] in
theorem sideColor_injective (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3) (f : F) (e y z : E)
    (he : e ∈ sides f) (hy : y ∈ sides f) (hz : z ∈ sides f)
    (hey : y ≠ e) (hez : z ≠ e)
    (hcode : sideColor sides hthree f e y = sideColor sides hthree f e z) : y = z := by
  have hy' := Finset.mem_erase.mpr ⟨hey, hy⟩
  have hz' := Finset.mem_erase.mpr ⟨hez, hz⟩
  simp only [sideColor, dif_pos he, dif_pos hy', dif_pos hz'] at hcode
  exact congrArg Subtype.val ((sideEmbedding sides hthree f e he).injective hcode)

structure Path (sides : F → Finset E) (a : E) (n : ℕ) where
  vertex : Fin (n + 1) → E
  fan : Fin n → F
  start : vertex 0 = a
  left : ∀ i : Fin n, vertex i.castSucc ∈ sides (fan i)
  right : ∀ i : Fin n, vertex i.succ ∈ sides (fan i)
  step_ne : ∀ i : Fin n, vertex i.castSucc ≠ vertex i.succ
  turn : ∀ (i : ℕ) (hi : i + 1 < n), fan ⟨i, by omega⟩ ≠ fan ⟨i + 1, hi⟩

noncomputable def code (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3) {a : E} {n : ℕ} (p : Path sides a n) :
    Fin n → Bool := fun i =>
  sideColor sides hthree (p.fan i) (p.vertex i.castSucc) (p.vertex i.succ)

private theorem remaining_incident_unique (sides : F → Finset E) (e : E)
    (hdegree : (incidents sides e).card ≤ 2) (prev f g : F)
    (hp : e ∈ sides prev) (hf : e ∈ sides f) (hg : e ∈ sides g)
    (hfp : f ≠ prev) (hgp : g ≠ prev) : f = g := by
  have hprev : prev ∈ incidents sides e := (mem_incidents _ _ _).mpr hp
  have hcard := Finset.card_erase_add_one hprev
  have hle : ((incidents sides e).erase prev).card ≤ 1 := by omega
  exact Finset.card_le_one.mp hle f
    (Finset.mem_erase.mpr ⟨hfp, (mem_incidents _ _ _).mpr hf⟩) g
    (Finset.mem_erase.mpr ⟨hgp, (mem_incidents _ _ _).mpr hg⟩)

/-- Equal binary words and the same boundary anchor determine the complete
edge path, even when the two paths came from different spin assignments. -/
theorem code_determines_vertices (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3)
    (hdegree : ∀ e, (incidents sides e).card ≤ 2)
    (a : E) (hanchor : (incidents sides a).card ≤ 1)
    {n : ℕ} (p q : Path sides a n) (hc : code sides hthree p = code sides hthree q) :
    p.vertex = q.vertex := by
  have step (k : ℕ) (hk : k < n)
      (hv : p.vertex ⟨k, by omega⟩ = q.vertex ⟨k, by omega⟩)
      (hprev : ∀ hp : 0 < k,
        p.fan ⟨k - 1, by omega⟩ = q.fan ⟨k - 1, by omega⟩) :
      p.fan ⟨k, hk⟩ = q.fan ⟨k, hk⟩ ∧
        p.vertex ⟨k + 1, by omega⟩ = q.vertex ⟨k + 1, by omega⟩ := by
    let i : Fin n := ⟨k, hk⟩
    have hv' : p.vertex i.castSucc = q.vertex i.castSucc := hv
    have hf : p.fan i = q.fan i := by
      by_cases hk0 : k = 0
      · subst k
        have hpa : a ∈ sides (p.fan i) := by
          have hh := p.left i
          change p.vertex 0 ∈ sides (p.fan i) at hh
          simpa only [p.start] using hh
        have hqa : a ∈ sides (q.fan i) := by
          have hh := q.left i
          change q.vertex 0 ∈ sides (q.fan i) at hh
          simpa only [q.start] using hh
        exact Finset.card_le_one.mp hanchor _ ((mem_incidents _ _ _).mpr hpa)
          _ ((mem_incidents _ _ _).mpr hqa)
      · have hkp : 0 < k := by omega
        let j : Fin n := ⟨k - 1, by omega⟩
        have hji : j.succ = i.castSucc := Fin.ext (by change k - 1 + 1 = k; omega)
        have hp : p.vertex i.castSucc ∈ sides (p.fan j) := by
          simpa only [hji] using p.right j
        have hq : p.vertex i.castSucc ∈ sides (q.fan i) := by
          rw [hv']
          exact q.left i
        have hpf : p.fan i ≠ p.fan j := by
          have hh := p.turn (k - 1) (by omega)
          have hjk : k - 1 + 1 = k := by omega
          simpa only [hjk] using hh.symm
        have hqf : q.fan i ≠ p.fan j := by
          rw [hprev hkp]
          have hh := q.turn (k - 1) (by omega)
          have hjk : k - 1 + 1 = k := by omega
          simpa only [hjk] using hh.symm
        exact remaining_incident_unique sides _ (hdegree _) (p.fan j) _ _
          hp (p.left i) hq hpf hqf
    refine ⟨hf, ?_⟩
    have hword := congrFun hc i
    change sideColor sides hthree (p.fan i) (p.vertex i.castSucc) (p.vertex i.succ) =
      sideColor sides hthree (q.fan i) (q.vertex i.castSucc) (q.vertex i.succ) at hword
    have hpRight : p.vertex i.succ ∈ sides (q.fan i) := by rw [← hf]; exact p.right i
    have hpNe : p.vertex i.succ ≠ q.vertex i.castSucc := by rw [← hv']; exact (p.step_ne i).symm
    rw [hf, hv'] at hword
    exact sideColor_injective sides hthree _ _ _ _ (q.left i) hpRight (q.right i)
      hpNe (q.step_ne i).symm hword
  have hind : ∀ k (hk : k < n), p.fan ⟨k, hk⟩ = q.fan ⟨k, hk⟩ ∧
      p.vertex ⟨k + 1, by omega⟩ = q.vertex ⟨k + 1, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact step 0 hk (p.start.trans q.start.symm) (by intro h; omega)
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      exact step (k + 1) hk hp.2 (fun _ => by simpa using hp.1)
  funext i
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    simpa only [hi0] using p.start.trans q.start.symm
  · have hk : i.val - 1 < n := by have := i.isLt; omega
    have hh := (hind (i.val - 1) hk).2
    have he : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i :=
      Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    simpa only [he] using hh

structure Presentation (sides : F → Finset E) (anchors : Finset E) (N : ℕ)
    (W : Finset E) where
  anchor : anchors
  steps : Fin N
  path : Path sides anchor.val steps.val
  range_eq : Finset.univ.image path.vertex = W

abbrev WordCode (anchors : Finset E) (N : ℕ) :=
  anchors × ((k : Fin N) × (Fin k.val → Bool))

noncomputable def presentationCode (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3) {anchors : Finset E} {N : ℕ} {W : Finset E}
    (p : Presentation sides anchors N W) : WordCode anchors N :=
  (p.anchor, ⟨p.steps, code sides hthree p.path⟩)

theorem presentationCode_determines_component (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3)
    (hdegree : ∀ e, (incidents sides e).card ≤ 2)
    (anchors : Finset E) (hanchor : ∀ a ∈ anchors, (incidents sides a).card ≤ 1)
    {N : ℕ} {W Z : Finset E}
    (p : Presentation sides anchors N W) (q : Presentation sides anchors N Z)
    (hc : presentationCode sides hthree p = presentationCode sides hthree q) : W = Z := by
  rcases p with ⟨a, n, p, hp⟩
  rcases q with ⟨b, m, q, hq⟩
  have hab : a = b := congrArg Prod.fst hc
  cases hab
  have hnm : n = m := congrArg (fun c : WordCode anchors N => c.2.1) hc
  cases hnm
  have hword : code sides hthree p = code sides hthree q := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd hc)).2
  have hv := code_determines_vertices sides hthree hdegree a.val (hanchor a.val a.property)
    p q hword
  rw [← hp, ← hq, hv]

omit [DecidableEq E] [DecidableEq F] [Fintype F] in
theorem binary_word_sum (N : ℕ) : (∑ k : Fin N, 2 ^ k.val) + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, pow_succ]
    omega

omit [DecidableEq E] [DecidableEq F] [Fintype F] in
theorem wordCode_card (anchors : Finset E) (N : ℕ) :
    Fintype.card (WordCode anchors N) = anchors.card * (2 ^ N - 1) := by
  have hsum := binary_word_sum N
  have heq : (∑ k : Fin N, 2 ^ k.val) = 2 ^ N - 1 := by omega
  simp only [WordCode, Fintype.card_prod, Fintype.card_coe, Fintype.card_sigma,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, heq]

/-- A family of complete walls with a proved path presentation is bounded
by the number of boundary anchors times all binary words shorter than N.
No probabilistic independence or contour-count premise is used. -/
theorem family_card_le (sides : F → Finset E)
    (hthree : ∀ f, (sides f).card ≤ 3)
    (hdegree : ∀ e, (incidents sides e).card ≤ 2)
    (anchors : Finset E) (hanchor : ∀ a ∈ anchors, (incidents sides a).card ≤ 1)
    (C : Finset (Finset E)) (N : ℕ)
    (hpresent : ∀ W ∈ C, Nonempty (Presentation sides anchors N W)) :
    C.card ≤ anchors.card * (2 ^ N - 1) := by
  classical
  let enc : C → WordCode anchors N := fun W =>
    presentationCode sides hthree (hpresent W.val W.property).some
  have hinj : Function.Injective enc := by
    intro W Z h
    apply Subtype.ext
    exact presentationCode_determines_component sides hthree hdegree anchors hanchor
      (hpresent W.val W.property).some (hpresent Z.val Z.property).some h
  have hh := Fintype.card_le_of_injective enc hinj
  simpa only [Fintype.card_coe, wordCode_card] using hh

end Research.FanPathEncoding
