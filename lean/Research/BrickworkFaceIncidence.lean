import Research.BrickworkFaceRealization
import Research.ContourStokes

/-!
# Exact site-gap indexing of the temporal brickwork faces

The cell level of an arrival at time t in neighboring site gap g is
`(t + 1 - g % 2) / 2`. The following all-size bijective indexing identifies
the concrete nine-case face inventory with the bounded cells of each gap.
This is the coordinate basis for checking global oriented incidence.
-/

namespace Research.BrickworkFaceIncidence

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.TemporalCore Research.ContourStokes
open scoped BigOperators

def topLevel (T g : ℕ) : ℕ := (T + 1 - g % 2) / 2

def level {L T : ℕ} (f : Face L T) : ℕ :=
  match f.val.kind.val with
  | 0 | 1 | 2 => (f.val.time.val + 2 - gap f % 2) / 2
  | 3 | 4 => 0
  | _ => topLevel T (gap f)

def faceKey {L T : ℕ} (f : Face L T) : ℕ × ℕ := (gap f, level f)

theorem faceKey_bounds {L T : ℕ} (f : Face L T) :
    (faceKey f).1 + 1 < L ∧ (faceKey f).2 ≤ topLevel T (faceKey f).1 := by
  rcases f with ⟨⟨k, t, j⟩, hf⟩
  fin_cases k <;> simp [admissible] at hf <;>
    simp [faceKey, gap, level, topLevel] <;> omega

set_option maxHeartbeats 2000000 in
/-- No two of the nine concrete face cases represent the same gap cell. -/
theorem faceKey_injective {L T : ℕ} : Function.Injective (@faceKey L T) := by
  rintro ⟨⟨k, t, j⟩, hf⟩ ⟨⟨k', t', j'⟩, hf'⟩ he
  have hg := congrArg Prod.fst he
  have hl := congrArg Prod.snd he
  have hall : k.val = k'.val ∧ t.val = t'.val ∧ j.val = j'.val := by
    fin_cases k <;> fin_cases k' <;> simp [admissible] at hf hf' <;>
      simp [faceKey, gap, level, topLevel] at hg hl <;> omega
  rcases hall with ⟨hk, ht, hj⟩
  cases Fin.ext hk
  cases Fin.ext ht
  cases Fin.ext hj
  rfl

set_option maxHeartbeats 1200000 in
/-- Every bounded gap cell is one of the actual nine face cases. -/
theorem faceKey_surjective {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (g b : ℕ) (hg : g + 1 < L)
    (hb : b ≤ topLevel T g) :
    ∃ f : Face L T, faceKey f = (g, b) := by
  by_cases hb0 : b = 0
  · subst b
    by_cases hge : g % 2 = 0
    · let f : Face L T := ⟨⟨3, ⟨0, by omega⟩, ⟨g, by omega⟩⟩, by
        simp [admissible]
        exact ⟨hL, hT, hLe, hge, hg⟩⟩
      exact ⟨f, by simp [f, faceKey, gap, level]⟩
    · let f : Face L T := ⟨⟨4, ⟨0, by omega⟩, ⟨g - 1, by omega⟩⟩, by
        simp [admissible]
        omega⟩
      refine ⟨f, ?_⟩
      simp [f, faceKey, gap, level]
      omega
  · by_cases hbt : b = topLevel T g
    · by_cases hge : g % 2 = (T - 1) % 2
      · let f : Face L T := ⟨⟨5, ⟨T - 1, by omega⟩, ⟨g, by omega⟩⟩, by
          simp [admissible]
          omega⟩
        exact ⟨f, by simp [f, faceKey, gap, level, hbt]⟩
      · by_cases hg0 : g = 0
        · subst g
          let f : Face L T := ⟨⟨7, ⟨T - 1, by omega⟩, ⟨0, by omega⟩⟩, by
            simp [admissible]
            omega⟩
          exact ⟨f, by simp [f, faceKey, gap, level, hbt]⟩
        · by_cases hgr : g = L - 2
          · subst g
            let f : Face L T := ⟨⟨8, ⟨T - 1, by omega⟩, ⟨L - 2, by omega⟩⟩, by
              simp [admissible]
              omega⟩
            exact ⟨f, by simp [f, faceKey, gap, level, hbt]⟩
          · let f : Face L T := ⟨⟨6, ⟨T - 1, by omega⟩, ⟨g - 1, by omega⟩⟩, by
              simp [admissible]
              omega⟩
            refine ⟨f, ?_⟩
            have hgg : g - 1 + 1 = g := by omega
            simp [f, faceKey, gap, level, hgg, hbt]
    · have hb' : b < topLevel T g := by omega
      let t := 2 * b + g % 2 - 2
      have ht : t + 2 < T := by dsimp [t]; unfold topLevel at hb'; omega
      have hte : t % 2 = g % 2 := by dsimp [t]; omega
      have hlevel : (t + 2 - g % 2) / 2 = b := by dsimp [t]; omega
      by_cases hg0 : g = 0
      · subst g
        let f : Face L T := ⟨⟨1, ⟨t, by omega⟩, ⟨0, by omega⟩⟩, by
          simp [admissible]
          omega⟩
        exact ⟨f, by simpa [f, faceKey, gap, level] using hlevel⟩
      · by_cases hgr : g = L - 2
        · subst g
          let f : Face L T := ⟨⟨2, ⟨t, by omega⟩, ⟨L - 2, by omega⟩⟩, by
            simp [admissible]
            omega⟩
          exact ⟨f, by simpa [f, faceKey, gap, level] using hlevel⟩
        · let f : Face L T := ⟨⟨0, ⟨t, by omega⟩, ⟨g, by omega⟩⟩, by
            simp [admissible]
            omega⟩
          exact ⟨f, by simpa [f, faceKey, gap, level] using hlevel⟩

set_option maxHeartbeats 1200000 in
/-- A physical arrival belongs to precisely the gap cell intersected by
that wire. The active-slot premise is the actual circuit condition. -/
theorem arrival_mem_boundary_iff {L T t i : ℕ} (f : Face L T)
    (ht : t < T) (hi : i < L) (ha : active L t i) :
    Edge.original (.arrival t i) ∈ boundary f ↔
      (i = gap f ∨ i = gap f + 1) ∧
        level f = (t + 1 - gap f % 2) / 2 := by
  rcases f with ⟨⟨k, u, j⟩, hf⟩
  unfold active at ha
  fin_cases k <;> simp [admissible] at hf <;>
    simp [boundary, gap, level, topLevel] <;> omega

set_option maxHeartbeats 1200000 in
theorem terminal_mem_boundary_iff {L T i : ℕ} (f : Face L T) (hi : i < L) :
    Edge.original (.terminal i) ∈ boundary f ↔
      (i = gap f ∨ i = gap f + 1) ∧ level f = topLevel T (gap f) := by
  rcases f with ⟨⟨k, u, j⟩, hf⟩
  fin_cases k <;> simp [admissible] at hf <;>
    simp [boundary, gap, level, topLevel] <;> omega

set_option maxHeartbeats 1200000 in
theorem bottom_mem_boundary_iff {L T i : ℕ} (f : Face L T) :
    Edge.original (.bottom i) ∈ boundary f ↔ gap f = i ∧ level f = 0 := by
  rcases f with ⟨⟨k, u, j⟩, hf⟩
  fin_cases k <;> simp [admissible] at hf <;>
    simp [boundary, gap, level, topLevel] <;> omega

set_option maxHeartbeats 1200000 in
theorem top_mem_boundary_iff {L T i : ℕ} (f : Face L T) :
    Edge.original (.top i) ∈ boundary f ↔
      gap f = i ∧ level f = topLevel T i := by
  rcases f with ⟨⟨k, u, j⟩, hf⟩
  fin_cases k <;> simp [admissible] at hf <;>
    simp [boundary, gap, level, topLevel] <;> omega

def physicalTime {L T : ℕ} : RealEdge L T → ℕ
  | .inl w => w.val.1.val
  | .inr _ => T

theorem physicalTime_le {L T : ℕ} (e : RealEdge L T) : physicalTime e ≤ T := by
  cases e with
  | inl w => exact Nat.le_of_lt w.val.1.isLt
  | inr i => exact Nat.le_refl T

theorem physical_mem_boundary_iff {L T : ℕ} (f : Face L T) (e : RealEdge L T) :
    encodeRealEdge e ∈ boundary f ↔
      ((edgeSite e).val = gap f ∨ (edgeSite e).val = gap f + 1) ∧
        level f = (physicalTime e + 1 - gap f % 2) / 2 := by
  cases e with
  | inl w => exact arrival_mem_boundary_iff f w.val.1.isLt w.val.2.isLt w.property
  | inr i => exact terminal_mem_boundary_iff f i.isLt

/-- Clockwise orientation: a face has its lower-numbered site on its
positive side and its higher-numbered site on its negative side. -/
def originalSign (g : ℕ) : Bond → ℤ
  | .arrival _ i | .terminal i => if i = g then 1 else -1
  | .bottom _ => -1
  | .top _ => 1

noncomputable def faceCoefficient {L T : ℕ} (f : Face L T) (e : Edge L T) : ℤ :=
  if e ∈ boundary f then
    match e with
    | .original b => originalSign (gap f) b
    | .diagonal _ _ => 0
  else 0

theorem faceCoefficient_real {L T : ℕ} (f : Face L T) (e : RealEdge L T) :
    faceCoefficient f (encodeRealEdge e) =
      (if faceKey f = ((edgeSite e).val,
        (physicalTime e + 1 - (edgeSite e).val % 2) / 2) then 1 else 0) -
      (if 0 < (edgeSite e).val ∧ faceKey f = ((edgeSite e).val - 1,
        (physicalTime e + 1 - ((edgeSite e).val - 1) % 2) / 2) then 1 else 0) := by
  classical
  have hh : faceCoefficient f (encodeRealEdge e) =
      if encodeRealEdge e ∈ boundary f then
        (if (edgeSite e).val = gap f then 1 else -1) else 0 := by
    cases e <;> rfl
  rw [hh]
  simp only [physical_mem_boundary_iff, faceKey, Prod.mk.injEq]
  split_ifs <;> omega

/-- The finite sum over the nine face kinds is exactly the indicator of
an admissible gap cell, proved from the concrete all-size bijection. -/
theorem sum_key_indicator {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T) (hLe : L % 2 = 0)
    (g b : ℕ) :
    (∑ f : Face L T, if faceKey f = (g, b) then (1 : ℤ) else 0) =
      if g + 1 < L ∧ b ≤ topLevel T g then 1 else 0 := by
  classical
  by_cases h : g + 1 < L ∧ b ≤ topLevel T g
  · obtain ⟨f₀, hf₀⟩ := faceKey_surjective hL hT hLe g b h.1 h.2
    have he (f : Face L T) : faceKey f = (g, b) ↔ f = f₀ := by
      constructor
      · intro hf
        exact faceKey_injective (hf.trans hf₀.symm)
      · rintro rfl
        exact hf₀
    simp_rw [he]
    simp [h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro f _
    have hf : faceKey f ≠ (g, b) := by
      intro he
      have hb := faceKey_bounds f
      rw [he] at hb
      exact h hb
    simp [hf]

/-- Exact cancellation of the two neighboring faces of every interior
physical wire; the two outer boundaries have coefficients +1 and -1. -/
theorem sum_faceCoefficient_real {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (e : RealEdge L T) :
    (∑ f : Face L T, faceCoefficient f (encodeRealEdge e)) =
      (if (edgeSite e).val + 1 < L then 1 else 0) -
        (if 0 < (edgeSite e).val then 1 else 0) := by
  classical
  have ht := physicalTime_le e
  have hi := (edgeSite e).isLt
  have hb (g : ℕ) : (physicalTime e + 1 - g % 2) / 2 ≤ topLevel T g := by
    unfold topLevel
    omega
  simp_rw [faceCoefficient_real]
  rw [Finset.sum_sub_distrib, sum_key_indicator hL hT hLe]
  simp only [hb, and_true]
  by_cases hi0 : 0 < (edgeSite e).val
  · simp only [hi0, true_and, if_true]
    rw [sum_key_indicator hL hT hLe]
    have hg : (edgeSite e).val - 1 + 1 < L := by omega
    simp [hg, hb]
  · simp [hi0]

theorem faceCoefficient_bottom {L T : ℕ} (f : Face L T) (i : ℕ) :
    faceCoefficient f (.original (.bottom i)) =
      -(if faceKey f = (i, 0) then 1 else 0) := by
  classical
  simp only [faceCoefficient, bottom_mem_boundary_iff, faceKey, Prod.mk.injEq,
    originalSign]
  split_ifs <;> rfl

theorem faceCoefficient_top {L T : ℕ} (f : Face L T) (i : ℕ) :
    faceCoefficient f (.original (.top i)) =
      if faceKey f = (i, topLevel T i) then 1 else 0 := by
  classical
  simp [faceCoefficient, top_mem_boundary_iff, faceKey, originalSign]

theorem sum_faceCoefficient_bottom {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (i : ℕ) (hi : i + 1 < L) :
    (∑ f : Face L T, faceCoefficient f (.original (.bottom i))) = -1 := by
  simp_rw [faceCoefficient_bottom]
  rw [Finset.sum_neg_distrib, sum_key_indicator hL hT hLe]
  simp [hi]

theorem sum_faceCoefficient_top {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (i : ℕ) (hi : i + 1 < L) :
    (∑ f : Face L T, faceCoefficient f (.original (.top i))) = 1 := by
  simp_rw [faceCoefficient_top]
  rw [sum_key_indicator hL hT hLe]
  simp [hi]

end Research.BrickworkFaceIncidence
