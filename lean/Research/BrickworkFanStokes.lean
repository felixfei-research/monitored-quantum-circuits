import Research.BrickworkFaceIncidence
import Mathlib.Algebra.BigOperators.Fin

/-!
# Oriented cancellation on the actual temporal fan triangulation

All coefficients are constructed from the concrete face cycles. The local
cycle identity and the cancellation of every fan diagonal are checked here,
so the componentwise Stokes identity can be instantiated without geometric
premises.
-/

namespace Research.BrickworkFanStokes

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.TemporalCore Research.ContourStokes
open scoped BigOperators

def orientation {L T : ℕ} (f : Face L T) : ℤ :=
  match f.val.kind.val with
  | 1 | 3 | 4 | 8 => -1
  | _ => 1

def bit (σ : RawVertex → Bool) (v : RawVertex) : ℤ := if σ v then 1 else 0

def directedWeight {V E : Type*} [DecidableEq V]
    (ends : E → V × V) (e : E) (u v : V) : ℤ :=
  if ends e = (u, v) then 1 else -1

theorem directedWeight_gradient {V E : Type*} [DecidableEq V]
    (ends : E → V × V) (σ : V → Bool) (e : E) (u v : V)
    (hc : connects ends e u v) :
    directedWeight ends e u v * spinGradient ends σ e =
      (if σ v then (1 : ℤ) else 0) - (if σ u then 1 else 0) := by
  rcases hc with hc | hc
  · simp [directedWeight, spinGradient, hc]
  · by_cases h : u = v
    · subst v
      simp [directedWeight, spinGradient, hc]
    · have hp : (v, u) ≠ (u, v) := by
        intro hp
        exact h (Prod.mk.inj hp).2
      simp only [directedWeight, spinGradient, hc, if_neg hp]
      ring

set_option maxHeartbeats 2000000 in
/-- The explicit boundary orientation has exactly the physical site-gap
sign. This checks orientation, not merely undirected triangle incidence. -/
theorem normalized_boundary_weight {L T : ℕ} (f : Face L T) (k : Fin 5)
    (hk : k.val < (boundary f).length) :
    faceCoefficient f (boundaryAt f k.val) = orientation f *
      directedWeight actualEnds (boundaryAt f k.val)
        (vertexAt f k.val) (vertexAt f ((k.val + 1) % (boundary f).length)) := by
  rcases f with ⟨⟨q, t, j⟩, hf⟩
  fin_cases q <;> fin_cases k <;>
    simp [admissible] at hf <;> simp [boundary] at hk <;>
    simp [faceCoefficient, originalSign, orientation, directedWeight,
      actualEnds, boundaryAt, boundary, vertexAt, vertices, gap,
      bondEnds, rawFrontier, ownerTime, active, gateLeft]
  all_goals try split_ifs
  all_goals try simp
  all_goals try simp only [RawVertex.gate.injEq] at *
  all_goals omega

theorem boundary_gradient {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k < (boundary f).length) (σ : RawVertex → Bool) :
    faceCoefficient f (boundaryAt f k) * spinGradient actualEnds σ (boundaryAt f k) =
      orientation f * (bit σ (vertexAt f ((k + 1) % (boundary f).length)) -
        bit σ (vertexAt f k)) := by
  rw [normalized_boundary_weight f
    ⟨k, lt_of_lt_of_le hk (boundary_length f).2⟩ hk]
  rw [mul_assoc, directedWeight_gradient actualEnds σ _ _ _ (boundary_cycle_nat f k hk)]
  rfl

def fanA {L T : ℕ} (f : Face L T) (k : ℕ) : Edge L T :=
  if k = 0 then boundaryAt f 0 else .diagonal f (k + 1)

def fanB {L T : ℕ} (f : Face L T) (k : ℕ) : Edge L T := boundaryAt f (k + 1)

def fanC {L T : ℕ} (f : Face L T) (k : ℕ) : Edge L T :=
  if k + 3 = (boundary f).length then boundaryAt f ((boundary f).length - 1)
  else .diagonal f (k + 2)

noncomputable def weightA {L T : ℕ} (f : Face L T) (k : ℕ) : ℤ :=
  if k = 0 then faceCoefficient f (boundaryAt f 0) else orientation f

noncomputable def weightB {L T : ℕ} (f : Face L T) (k : ℕ) : ℤ :=
  faceCoefficient f (boundaryAt f (k + 1))

noncomputable def weightC {L T : ℕ} (f : Face L T) (k : ℕ) : ℤ :=
  if k + 3 = (boundary f).length then faceCoefficient f (boundaryAt f ((boundary f).length - 1))
  else -orientation f

noncomputable def fanCoefficient {L T : ℕ} (f : Face L T) (k : ℕ) (e : Edge L T) : ℤ :=
  (if e = fanA f k then weightA f k else 0) +
  (if e = fanB f k then weightB f k else 0) +
  (if e = fanC f k then weightC f k else 0)

theorem fanTriangle_eq {L T : ℕ} (f : Face L T) (k : ℕ) :
    fanTriangle f k = {fanA f k, fanB f k, fanC f k} := rfl

theorem fanCoefficient_support {L T : ℕ} (f : Face L T) (k : ℕ) (e : Edge L T)
    (he : e ∉ fanTriangle f k) : fanCoefficient f k e = 0 := by
  classical
  simp only [fanTriangle_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  simp [fanCoefficient, he.1, he.2.1, he.2.2]

theorem weightA_gradient {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k + 2 < (boundary f).length) (σ : RawVertex → Bool) :
    weightA f k * spinGradient actualEnds σ (fanA f k) =
      orientation f * (bit σ (vertexAt f (k + 1)) - bit σ (vertexAt f 0)) := by
  by_cases h : k = 0
  · subst k
    have hb := boundary_gradient f 0 (by omega) σ
    simpa only [weightA, fanA, if_true, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < (boundary f).length)] using hb
  · simp [weightA, fanA, h, spinGradient, actualEnds, bit]

theorem weightB_gradient {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k + 2 < (boundary f).length) (σ : RawVertex → Bool) :
    weightB f k * spinGradient actualEnds σ (fanB f k) =
      orientation f * (bit σ (vertexAt f (k + 2)) - bit σ (vertexAt f (k + 1))) := by
  have hb := boundary_gradient f (k + 1) (by omega) σ
  simpa only [weightB, fanB, Nat.add_assoc, Nat.mod_eq_of_lt hk] using hb

theorem weightC_gradient {L T : ℕ} (f : Face L T) (k : ℕ)
    (σ : RawVertex → Bool) :
    weightC f k * spinGradient actualEnds σ (fanC f k) =
      orientation f * (bit σ (vertexAt f 0) - bit σ (vertexAt f (k + 2))) := by
  by_cases h : k + 3 = (boundary f).length
  · have he : (boundary f).length - 1 = k + 2 := by omega
    have hb := boundary_gradient f ((boundary f).length - 1) (by omega) σ
    have hm : ((boundary f).length - 1 + 1) % (boundary f).length = 0 := by
      rw [show (boundary f).length - 1 + 1 = (boundary f).length by omega]
      exact Nat.mod_self _
    simpa only [weightC, fanC, h, if_true, hm, he, Nat.mod_self] using hb
  · simp only [weightC, fanC, h, if_false, spinGradient, actualEnds, bit]
    ring

/-- Every actual fan triangle has zero oriented spin-gradient sum. -/
theorem fan_cycle_zero {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k + 2 < (boundary f).length) (σ : RawVertex → Bool) :
    (∑ e ∈ fanTriangle f k, fanCoefficient f k e * spinGradient actualEnds σ e) = 0 := by
  classical
  simp only [fanCoefficient, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']
  have ha : fanA f k ∈ fanTriangle f k := by rw [fanTriangle_eq]; simp
  have hb : fanB f k ∈ fanTriangle f k := by rw [fanTriangle_eq]; simp
  have hc : fanC f k ∈ fanTriangle f k := by rw [fanTriangle_eq]; simp
  simp only [ha, hb, hc, if_true]
  rw [weightA_gradient f k hk σ, weightB_gradient f k hk σ, weightC_gradient f k σ]
  ring

theorem boundary_nodup {L T : ℕ} (f : Face L T) : (boundary f).Nodup := by
  rcases f with ⟨⟨q, t, j⟩, hf⟩
  fin_cases q <;> simp [admissible] at hf <;> simp [boundary, List.nodup_cons]
  all_goals omega

theorem boundaryAt_mem {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k < (boundary f).length) : boundaryAt f k ∈ boundary f := by
  rw [boundaryAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem hk

theorem boundaryAt_inj {L T : ℕ} (f : Face L T) {a b : ℕ}
    (ha : a < (boundary f).length) (hb : b < (boundary f).length) :
    boundaryAt f a = boundaryAt f b ↔ a = b := by
  simp only [boundaryAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some]
  exact (boundary_nodup f).getElem_inj_iff

/-- Internal fan diagonals cancel algebraically, for every original
face size in the actual inventory. -/
theorem fan_sum_boundary {L T : ℕ} (f : Face L T) (e : Edge L T) :
    (∑ k ∈ (Finset.univ : Finset (Fin 3)).filter
      (fun k => k.val + 2 < (boundary f).length), fanCoefficient f k.val e) =
      ∑ k : Fin 5, if k.val < (boundary f).length then
        (if e = boundaryAt f k.val then faceCoefficient f (boundaryAt f k.val) else 0)
        else 0 := by
  classical
  have hl := boundary_length f
  have hn : (boundary f).length = 3 ∨ (boundary f).length = 4 ∨
      (boundary f).length = 5 := by omega
  rcases hn with hn | hn | hn
  all_goals
    by_cases h2 : e = .diagonal f 2
    <;> by_cases h3 : e = .diagonal f 3
    <;> simp [Finset.sum_filter, Fin.sum_univ_succ, fanCoefficient,
      fanA, fanB, fanC, weightA, weightB, weightC, hn, h2, h3]
    <;> ring

theorem boundary_sum_coefficient {L T : ℕ} (f : Face L T) (e : Edge L T) :
    (∑ k : Fin 5, if k.val < (boundary f).length then
      (if e = boundaryAt f k.val then faceCoefficient f (boundaryAt f k.val) else 0)
      else 0) = faceCoefficient f e := by
  classical
  by_cases he : e ∈ boundary f
  · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
    have hget : boundaryAt f k = e := by
      simpa only [boundaryAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some] using hke
    let kf : Fin 5 := ⟨k, lt_of_lt_of_le hk (boundary_length f).2⟩
    rw [Finset.sum_eq_single kf]
    · simp [kf, hk, hget]
    · intro j _ hj
      by_cases hjb : j.val < (boundary f).length
      · have hne : e ≠ boundaryAt f j.val := by
          intro hjget
          have heq := (boundaryAt_inj f hk hjb).mp (hget.trans hjget)
          exact hj (Fin.ext heq.symm)
        simp [hjb, hne]
      · simp [hjb]
    · intro h
      exact False.elim (h (Finset.mem_univ kf))
  · have hz : faceCoefficient f e = 0 := by simp [faceCoefficient, he]
    rw [hz]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < (boundary f).length
    · have hne : e ≠ boundaryAt f k.val := by
        intro heq
        exact he (heq ▸ boundaryAt_mem f k.val hk)
      simp [hk, hne]
    · simp [hk]

theorem fan_sum_coefficient {L T : ℕ} (f : Face L T) (e : Edge L T) :
    (∑ k ∈ (Finset.univ : Finset (Fin 3)).filter
      (fun k => k.val + 2 < (boundary f).length), fanCoefficient f k.val e) =
        faceCoefficient f e :=
  (fan_sum_boundary f e).trans (boundary_sum_coefficient f e)

abbrev Fan (L T : ℕ) := Σ f : Face L T, {k : Fin 3 // k.val + 2 < (boundary f).length}

noncomputable def fanTri {L T : ℕ} (f : Fan L T) : Finset (Edge L T) :=
  fanTriangle f.1 f.2.val.val

noncomputable def incidence {L T : ℕ} (f : Fan L T) (e : Edge L T) : ℤ :=
  fanCoefficient f.1 f.2.val.val e

theorem triangles_eq_image {L T : ℕ} :
    triangles L T = Finset.univ.image (@fanTri L T) := by
  classical
  ext tri
  constructor
  · intro ht
    rcases Finset.mem_biUnion.mp ht with ⟨f, _, himage⟩
    rcases Finset.mem_image.mp himage with ⟨k, hkmem, rfl⟩
    exact Finset.mem_image.mpr
      ⟨⟨f, ⟨k, (Finset.mem_filter.mp hkmem).2⟩⟩, Finset.mem_univ _, rfl⟩
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨f, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨f.1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨f.2.val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2.property⟩, rfl⟩⟩

theorem sum_incidence_eq_faces {L T : ℕ} (e : Edge L T) :
    (∑ f : Fan L T, incidence f e) = ∑ f : Face L T, faceCoefficient f e := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  change (∑ k : {k : Fin 3 // k.val + 2 < (boundary f).length},
    fanCoefficient f k.val.val e) = _
  rw [← Finset.sum_subtype
    ((Finset.univ : Finset (Fin 3)).filter (fun k => k.val + 2 < (boundary f).length))
    (by intro k; simp) (fun k => fanCoefficient f k.val e)]
  exact fan_sum_coefficient f e

/-- The generic discrete Stokes theorem is instantiated by the actual
brickwork cycles and actual fan incidence, with no local-cycle premise. -/
theorem actual_component_stokes {L T : ℕ} (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) :
    (∑ e ∈ W, (∑ f : Face L T, faceCoefficient f e) * spinGradient actualEnds σ e) = 0 := by
  classical
  rw [triangles_eq_image] at hW
  have hs := component_stokes actualEnds fanTri σ incidence
    (fun f e he => fanCoefficient_support f.1 f.2.val.val e he)
    (fun f => fan_cycle_zero f.1 f.2.val.val f.2.property σ) hW
  simpa only [sum_incidence_eq_faces] using hs

end Research.BrickworkFanStokes
