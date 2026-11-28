import Research.BrickworkFaces

/-!
# Physical realization of the all-size temporal fan inventory

The vertex coordinates below embed the finite physical graph. Every original
face is given its actual cyclic vertex list; fan diagonals connect vertices
of that list. This makes the `GenuineTriangle` input to `TemporalCore` a
derived geometric fact rather than an additional assumption.
-/

namespace Research.BrickworkFaceRealization

open Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkFaces Research.TemporalCore

inductive RawVertex where
  | input : ℕ → RawVertex
  | gate : ℕ → ℕ → RawVertex
  | output : ℕ → RawVertex
  deriving DecidableEq

def embedVertex {L T : ℕ} : Vertex L T → RawVertex
  | .input i => .input i.val
  | .gate t j => .gate t.val j.val
  | .output i => .output i.val

def rawFrontier (L t i : ℕ) : RawVertex :=
  if t = 0 then .input i
  else .gate (ownerTime L (t - 1) i) (gateLeft (ownerTime L (t - 1) i) i)

def bondEnds (L T : ℕ) : Bond → RawVertex × RawVertex
  | .arrival t i => (rawFrontier L t i, .gate t (gateLeft t i))
  | .terminal i => (rawFrontier L T i, .output i)
  | .bottom i => (.input i, .input (i + 1))
  | .top i => (.output i, .output (i + 1))

theorem rawFrontier_embeds {L T t : ℕ} (ht : t ≤ T) (i : Fin L) :
    rawFrontier L t i.val = embedVertex (frontier (T := T) t i) := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [frontier_at_owner (by omega)]
    simp [rawFrontier, embedVertex, gateLeftFin]

/-- The raw-coordinate graph agrees on every physical edge with the graph
used by the Bell--SWAP construction and the mask pushforward. -/
theorem encoded_real_endpoints {L T : ℕ} (e : RealEdge L T) :
    (match encodeRealEdge e with
     | .original b => bondEnds L T b
     | .diagonal _ _ => (.input 0, .input 0)) =
      (embedVertex (edgeEnds e).1, embedVertex (edgeEnds e).2) := by
  cases e with
  | inl w =>
    simp only [encodeRealEdge, bondEnds, edgeEnds, embedVertex, gateLeftFin]
    rw [rawFrontier_embeds (Nat.le_of_lt w.val.1.isLt)]
    rfl
  | inr i =>
    simp only [encodeRealEdge, bondEnds, edgeEnds, embedVertex]
    rw [rawFrontier_embeds (Nat.le_refl T)]
    rfl

def vertices {L T : ℕ} (f : Face L T) : List RawVertex :=
  let t := f.val.time.val
  let j := f.val.site.val
  let g := RawVertex.gate
  let a := RawVertex.input
  let o := RawVertex.output
  match f.val.kind.val with
  | 0 => [g t j, g (t + 1) (j - 1), g (t + 2) j, g (t + 1) (j + 1)]
  | 1 => [g t 0, g (t + 1) 1, g (t + 2) 0]
  | 2 => [g t (L - 2), g (t + 1) (L - 3), g (t + 2) (L - 2)]
  | 3 => [a j, a (j + 1), g 0 j]
  | 4 => [g 0 j, a (j + 1), a (j + 2), g 0 (j + 2), g 1 (j + 1)]
  | 5 => [g t j, o j, o (j + 1)]
  | 6 => [g t j, o (j + 1), o (j + 2), g t (j + 2), g (t - 1) (j + 1)]
  | 7 => [g (t - 1) 0, o 0, o 1, g t 1]
  | _ => [g (t - 1) (L - 2), o (L - 1), o (L - 2), g t (L - 3)]

def vertexAt {L T : ℕ} (f : Face L T) (k : ℕ) : RawVertex :=
  (vertices f).getD k (.input 0)

def actualEnds {L T : ℕ} : Edge L T → RawVertex × RawVertex
  | .original b => bondEnds L T b
  | .diagonal f k => (vertexAt f 0, vertexAt f k)

theorem actualEnds_real {L T : ℕ} (e : RealEdge L T) :
    actualEnds (encodeRealEdge e) =
      (embedVertex (edgeEnds e).1, embedVertex (edgeEnds e).2) := by
  cases e with
  | inl w => exact encoded_real_endpoints (.inl w)
  | inr i => exact encoded_real_endpoints (.inr i)

theorem vertices_length {L T : ℕ} (f : Face L T) :
    (vertices f).length = (boundary f).length := by
  rcases f with ⟨⟨k, t, j⟩, hf⟩
  fin_cases k <;> simp [vertices, boundary]

theorem vertices_nodup {L T : ℕ} (f : Face L T) : (vertices f).Nodup := by
  rcases f with ⟨⟨k, t, j⟩, hf⟩
  fin_cases k <;> simp [admissible] at hf <;>
    simp [vertices, List.nodup_cons]
  all_goals omega

set_option maxHeartbeats 1200000 in
theorem boundary_cycle {L T : ℕ} (f : Face L T) (k : Fin 5)
    (hk : k.val < (boundary f).length) :
    connects actualEnds (boundaryAt f k.val)
      (vertexAt f k.val) (vertexAt f ((k.val + 1) % (boundary f).length)) := by
  rcases f with ⟨⟨q, t, j⟩, hf⟩
  fin_cases q <;> fin_cases k <;>
    simp [admissible] at hf <;> simp [boundary] at hk <;>
    simp [connects, actualEnds, boundaryAt, boundary, vertexAt, vertices,
      bondEnds, rawFrontier, ownerTime, active, gateLeft]
  all_goals try split_ifs
  all_goals try simp
  all_goals omega

theorem vertexAt_inj {L T : ℕ} (f : Face L T) {a b : ℕ}
    (ha : a < (boundary f).length) (hb : b < (boundary f).length) :
    vertexAt f a = vertexAt f b ↔ a = b := by
  have ha' : a < (vertices f).length := by rw [vertices_length]; exact ha
  have hb' : b < (vertices f).length := by rw [vertices_length]; exact hb
  simp only [vertexAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', Option.getD_some]
  exact (vertices_nodup f).getElem_inj_iff

theorem boundary_cycle_nat {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k < (boundary f).length) :
    connects actualEnds (boundaryAt f k)
      (vertexAt f k) (vertexAt f ((k + 1) % (boundary f).length)) :=
  boundary_cycle f ⟨k, lt_of_lt_of_le hk (boundary_length f).2⟩ hk

/-- Every fan triangle is the 3-cycle on three distinct actual primal
vertices. No abstract triangulation or triangle-validity premise is used. -/
theorem fanTriangle_genuine {L T : ℕ} (f : Face L T) (k : ℕ)
    (hk : k + 2 < (boundary f).length) :
    GenuineTriangle actualEnds (fanTriangle f k) := by
  classical
  have h0 : 0 < (boundary f).length := by have := (boundary_length f).1; omega
  have h1 : k + 1 < (boundary f).length := by omega
  refine ⟨vertexAt f 0, vertexAt f (k + 1), vertexAt f (k + 2),
    if k = 0 then boundaryAt f 0 else .diagonal f (k + 1),
    boundaryAt f (k + 1),
    if k + 3 = (boundary f).length then boundaryAt f ((boundary f).length - 1)
      else .diagonal f (k + 2), ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro he
    have := (vertexAt_inj f h0 h1).mp he
    omega
  · intro he
    have := (vertexAt_inj f h1 hk).mp he
    omega
  · intro he
    have := (vertexAt_inj f hk h0).mp he
    omega
  · split_ifs with h
    · subst k
      simpa only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < (boundary f).length)]
        using boundary_cycle_nat f 0 h0
    · exact Or.inl rfl
  · simpa only [Nat.add_assoc, Nat.mod_eq_of_lt hk]
      using boundary_cycle_nat f (k + 1) h1
  · split_ifs with h
    · have he : (boundary f).length - 1 = k + 2 := by omega
      have hlast := boundary_cycle_nat f ((boundary f).length - 1) (by omega)
      rw [he] at hlast
      have hm : (k + 2 + 1) % (boundary f).length = 0 := by
        rw [show k + 2 + 1 = (boundary f).length by omega]
        exact Nat.mod_self _
      rw [hm] at hlast
      simpa only [he] using hlast
    · exact Or.inr rfl

/-- The concrete all-size temporal face inventory supplies the exact
`GenuineTriangle` premise required by the already verified cylinder theorem. -/
theorem actual_triangles_genuine {L T : ℕ} {tri : Finset (Edge L T)}
    (ht : tri ∈ triangles L T) : GenuineTriangle actualEnds tri := by
  classical
  rcases Finset.mem_biUnion.mp ht with ⟨f, _, himage⟩
  rcases Finset.mem_image.mp himage with ⟨k, hkmem, rfl⟩
  exact fanTriangle_genuine f k.val (Finset.mem_filter.mp hkmem).2

end Research.BrickworkFaceRealization
