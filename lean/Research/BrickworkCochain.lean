import Research.BrickworkLength

/-!
# Integrating a complete component's restricted gradient

The potential is constructed along the chronological physical wires. The
actual bottom, bulk and side face equations force the two incoming values
at every matching gate to agree. Top face equations identify the output
potential differences. Thus a contour component gives a physical edge cut
without a Jordan or separation hypothesis.
-/

namespace Research.BrickworkCochain

attribute [local instance] Classical.propDecidable

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.BrickworkCoverage Research.BrickworkPathCounting
open Research.BrickworkLength Research.TemporalCore Research.ContourStokes
open scoped BigOperators

noncomputable def weight {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (e : Edge L T) : ℤ :=
  if e ∈ W then spinGradient actualEnds σ e else 0

noncomputable def arrival {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (t i : ℕ) : ℤ := weight σ W (.original (.arrival t i))

noncomputable def bottom {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (i : ℕ) : ℤ := weight σ W (.original (.bottom i))

noncomputable def terminal {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (i : ℕ) : ℤ := weight σ W (.original (.terminal i))

noncomputable def top {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (i : ℕ) : ℤ := weight σ W (.original (.top i))

noncomputable def wirePotential {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (t i : ℕ) : ℤ :=
  (∑ j ∈ Finset.range i, bottom σ W j) + (∑ s ∈ Finset.range t, arrival σ W s i)

theorem wirePotential_succ {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (t i : ℕ) :
    wirePotential σ W (t + 1) i = wirePotential σ W t i + arrival σ W t i := by
  simp only [wirePotential, Finset.sum_range_succ]
  ring

theorem wirePotential_zero_succ {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (i : ℕ) :
    wirePotential σ W 0 (i + 1) = wirePotential σ W 0 i + bottom σ W i := by
  simp [wirePotential, Finset.sum_range_succ]

theorem arrival_inactive {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hsub : W ⊆ inventory L T)
    (t i : ℕ) (ha : ¬ active L t i) : arrival σ W t i = 0 := by
  have hn : (Edge.original (.arrival t i) : Edge L T) ∉ W := by
    intro he
    exact ha (inventory_valid (hsub he)).2.2
  simp [arrival, weight, hn]

theorem nodup_list_sum {α : Type*} [DecidableEq α] (l : List α) (h : l.Nodup)
    (f : α → ℤ) : (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn := List.nodup_cons.mp h
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hn.1), ih hn.2]

/-- Restricting the spin gradient to one complete component still has zero
cycle sum on every actual original face. -/
theorem component_list_cycle_zero {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) (f : Face L T) :
    ((boundary f).map (fun e => faceCoefficient f e * weight σ W e)).sum = 0 := by
  rw [nodup_list_sum _ (boundary_nodup f)]
  have heq : (∑ e ∈ (boundary f).toFinset, faceCoefficient f e * weight σ W e) =
      ∑ e ∈ W, faceCoefficient f e * spinGradient actualEnds σ e := by
    calc
      _ = ∑ e ∈ (boundary f).toFinset.filter (fun e => e ∈ W),
          faceCoefficient f e * spinGradient actualEnds σ e := by
        simp [weight, Finset.sum_filter, mul_ite]
      _ = ∑ e ∈ W.filter (fun e => e ∈ (boundary f).toFinset),
          faceCoefficient f e * spinGradient actualEnds σ e := by
        congr 1
        ext e
        simp [and_comm]
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ boundary f
        · simp [he]
        · simp [he, faceCoefficient]
  exact heq.trans (component_face_cycle_zero σ W hW f)

/-- The concrete incoming-wire equation at the first full matching. -/
theorem first_gate_equation {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T) (hLe : L % 2 = 0)
    (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (g : ℕ) (hg : g + 1 < L)
    (hp : g % 2 = 0) :
    arrival σ W 0 g - arrival σ W 0 (g + 1) = bottom σ W g := by
  let f : Face L T := ⟨⟨3, ⟨0, by omega⟩, ⟨g, by omega⟩⟩, by
    simp [admissible]
    exact ⟨hL, hT, hLe, hp, hg⟩⟩
  have hz := component_list_cycle_zero σ W hW f
  simp [f, boundary, faceCoefficient, gap, originalSign] at hz
  change -bottom σ W g + (-arrival σ W 0 (g + 1) + arrival σ W 0 g) = 0 at hz
  omega

theorem shifted_first_gate_equation {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (g : ℕ) (hg : g + 1 < L)
    (hp : g % 2 = 1) :
    arrival σ W 0 g + arrival σ W 1 g -
      arrival σ W 0 (g + 1) - arrival σ W 1 (g + 1) = bottom σ W g := by
  have hgm : g - 1 + 1 = g := by omega
  have hgp : g - 1 + 2 = g + 1 := by omega
  let f : Face L T := ⟨⟨4, ⟨0, by omega⟩, ⟨g - 1, by omega⟩⟩, by
    simp [admissible]
    omega⟩
  have hz := component_list_cycle_zero σ W hW f
  simp [f, boundary, faceCoefficient, gap, originalSign, hgm, hgp] at hz
  change arrival σ W 0 g + (-bottom σ W g + (-arrival σ W 0 (g + 1) +
    (-arrival σ W 1 (g + 1) + arrival σ W 1 g))) = 0 at hz
  omega

/-- The bulk and endpoint face cases give the same two-step conservation
law once the physically idle endpoint opportunity is removed. -/
theorem later_gate_equation {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (hsub : W ⊆ inventory L T)
    (t g : ℕ) (ht : t < T) (ht2 : 2 ≤ t) (hg : g + 1 < L)
    (hp : g % 2 = t % 2) :
    arrival σ W (t - 1) g + arrival σ W t g =
      arrival σ W (t - 1) (g + 1) + arrival σ W t (g + 1) := by
  have htm : t - 2 + 1 = t - 1 := by omega
  have htp : t - 2 + 2 = t := by omega
  by_cases hg0 : g = 0
  · subst g
    let f : Face L T := ⟨⟨1, ⟨t - 2, by omega⟩, ⟨0, by omega⟩⟩, by
      simp [admissible]
      omega⟩
    have hz := component_list_cycle_zero σ W hW f
    simp [f, boundary, faceCoefficient, gap, originalSign, htm, htp] at hz
    have hi := arrival_inactive σ W hsub (t - 1) 0 (by simp [active]; omega)
    change -arrival σ W (t - 1) 1 + (-arrival σ W t 1 + arrival σ W t 0) = 0 at hz
    simp only [Nat.zero_add]
    omega
  · by_cases hgr : g = L - 2
    · subst g
      have hgp : L - 2 + 1 = L - 1 := by omega
      let f : Face L T := ⟨⟨2, ⟨t - 2, by omega⟩, ⟨L - 2, by omega⟩⟩, by
        simp [admissible]
        omega⟩
      have hz := component_list_cycle_zero σ W hW f
      simp [f, boundary, faceCoefficient, gap, originalSign, htm, htp,
        show L - 1 ≠ L - 2 by omega] at hz
      have hi := arrival_inactive σ W hsub (t - 1) (L - 1) (by simp [active]; omega)
      change arrival σ W (t - 1) (L - 2) + (arrival σ W t (L - 2) +
        -arrival σ W t (L - 1)) = 0 at hz
      rw [hgp]
      omega
    · let f : Face L T := ⟨⟨0, ⟨t - 2, by omega⟩, ⟨g, by omega⟩⟩, by
        simp [admissible]
        omega⟩
      have hz := component_list_cycle_zero σ W hW f
      simp [f, boundary, faceCoefficient, gap, originalSign, htm, htp] at hz
      change arrival σ W (t - 1) g + (arrival σ W t g +
        (-arrival σ W t (g + 1) + -arrival σ W (t - 1) (g + 1))) = 0 at hz
      omega

theorem gate_potential_equal {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (hsub : W ⊆ inventory L T)
    (t g : ℕ) (ht : t < T) (hg : g + 1 < L) (hp : g % 2 = t % 2) :
    wirePotential σ W (t + 1) g = wirePotential σ W (t + 1) (g + 1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht0 : t = 0
    · subst t
      have he := first_gate_equation hL hT hLe σ W hW g hg hp
      rw [wirePotential_succ, wirePotential_succ, wirePotential_zero_succ]
      omega
    · by_cases ht1 : t = 1
      · subst t
        have he := shifted_first_gate_equation hL hT hLe σ W hW g hg hp
        rw [show 1 + 1 = 2 from rfl, show 2 = 1 + 1 from rfl, wirePotential_succ,
          wirePotential_succ, wirePotential_succ, wirePotential_succ,
          wirePotential_zero_succ]
        omega
      · have he := later_gate_equation hL hT hLe σ W hW hsub t g ht (by omega) hg hp
        have hi := ih (t - 2) (by omega) (by omega) (by omega)
        have htm : t - 2 + 1 = t - 1 := by omega
        rw [htm] at hi
        have hprev : t = (t - 1) + 1 := by omega
        have hpg := wirePotential_succ σ W (t - 1) g
        have hpg1 := wirePotential_succ σ W (t - 1) (g + 1)
        rw [← hprev] at hpg hpg1
        rw [wirePotential_succ, wirePotential_succ, hpg, hpg1]
        omega


theorem final_gate_equation {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T) (hLe : L % 2 = 0)
    (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (g : ℕ) (hg : g + 1 < L)
    (hp : g % 2 = (T - 1) % 2) :
    terminal σ W g + top σ W g = terminal σ W (g + 1) := by
  let f : Face L T := ⟨⟨5, ⟨T - 1, by omega⟩, ⟨g, by omega⟩⟩, by
    simp [admissible]
    omega⟩
  have hz := component_list_cycle_zero σ W hW f
  simp [f, boundary, faceCoefficient, gap, originalSign] at hz
  change terminal σ W g + (top σ W g + -terminal σ W (g + 1)) = 0 at hz
  omega

theorem shifted_final_gate_equation {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (hsub : W ⊆ inventory L T)
    (g : ℕ) (hg : g + 1 < L) (hp : g % 2 ≠ (T - 1) % 2) :
    arrival σ W (T - 1) g + terminal σ W g + top σ W g =
      arrival σ W (T - 1) (g + 1) + terminal σ W (g + 1) := by
  by_cases hg0 : g = 0
  · subst g
    let f : Face L T := ⟨⟨7, ⟨T - 1, by omega⟩, ⟨0, by omega⟩⟩, by
      simp [admissible]
      omega⟩
    have hz := component_list_cycle_zero σ W hW f
    simp [f, boundary, faceCoefficient, gap, originalSign] at hz
    have hi := arrival_inactive σ W hsub (T - 1) 0 (by simp [active]; omega)
    change terminal σ W 0 + (top σ W 0 +
      (-terminal σ W 1 + -arrival σ W (T - 1) 1)) = 0 at hz
    simp only [Nat.zero_add]
    omega
  · by_cases hgr : g = L - 2
    · subst g
      have hgp : L - 2 + 1 = L - 1 := by omega
      let f : Face L T := ⟨⟨8, ⟨T - 1, by omega⟩, ⟨L - 2, by omega⟩⟩, by
        simp [admissible]
        omega⟩
      have hz := component_list_cycle_zero σ W hW f
      simp [f, boundary, faceCoefficient, gap, originalSign,
        show L - 1 ≠ L - 2 by omega] at hz
      have hi := arrival_inactive σ W hsub (T - 1) (L - 1) (by simp [active]; omega)
      change -terminal σ W (L - 1) + (top σ W (L - 2) +
        (terminal σ W (L - 2) + arrival σ W (T - 1) (L - 2))) = 0 at hz
      rw [hgp]
      omega
    · have hgm : g - 1 + 1 = g := by omega
      have hgp : g - 1 + 2 = g + 1 := by omega
      let f : Face L T := ⟨⟨6, ⟨T - 1, by omega⟩, ⟨g - 1, by omega⟩⟩, by
        simp [admissible]
        omega⟩
      have hz := component_list_cycle_zero σ W hW f
      simp [f, boundary, faceCoefficient, gap, originalSign, hgm, hgp] at hz
      change terminal σ W g + (top σ W g + (-terminal σ W (g + 1) +
        (-arrival σ W (T - 1) (g + 1) + arrival σ W (T - 1) g))) = 0 at hz
      omega

noncomputable def outputPotential {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (i : ℕ) : ℤ :=
  wirePotential σ W T i + terminal σ W i

/-- Top dummy gradients are the exact differences of the integrated
physical output potentials. -/
theorem output_potential_step {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (hW : occurs actualEnds (triangles L T) σ W) (hsub : W ⊆ inventory L T)
    (g : ℕ) (hg : g + 1 < L) :
    outputPotential σ W (g + 1) = outputPotential σ W g + top σ W g := by
  by_cases hp : g % 2 = (T - 1) % 2
  · have he := final_gate_equation hL hT hLe σ W hW g hg hp
    have hb := gate_potential_equal hL hT hLe σ W hW hsub (T - 1) g (by omega) hg hp
    rw [show T - 1 + 1 = T by omega] at hb
    unfold outputPotential
    omega
  · have he := shifted_final_gate_equation hL hT hLe σ W hW hsub g hg hp
    have hb := gate_potential_equal hL hT hLe σ W hW hsub (T - 2) g (by omega) hg (by omega)
    rw [show T - 2 + 1 = T - 1 by omega] at hb
    have hg₀ := wirePotential_succ σ W (T - 1) g
    have hg₁ := wirePotential_succ σ W (T - 1) (g + 1)
    rw [show T - 1 + 1 = T by omega] at hg₀ hg₁
    unfold outputPotential
    omega

noncomputable def vertexPotential {L T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge L T)) : Vertex L T → ℤ
  | .input i => wirePotential σ W 0 i.val
  | .gate t j => wirePotential σ W (t.val + 1) j.val
  | .output i => outputPotential σ W i.val

theorem potential_frontier {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T) (t : ℕ) (ht : t ≤ T) (i : Fin (2 * n)) :
    vertexPotential σ W (frontier t i) = wirePotential σ W t i.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < T := by omega
    by_cases ha : active (2 * n) t i.val
    · rw [frontier_succ_active i ht' ha]
      change wirePotential σ W (t + 1) (gateLeft t i.val) = _
      have hv := active_gate_valid i.isLt ha
      rcases hv.2.2 with he | he
      · rw [← he]
      · have heq := gate_potential_equal (by omega) hT (by omega) σ W hW hsub t
          (gateLeft t i.val) ht' hv.2.1 hv.1
        simpa only [← he] using heq
    · rw [frontier_succ_inactive i ht' ha, ih (by omega), wirePotential_succ,
        arrival_inactive σ W hsub t i.val ha, add_zero]

/-- Every physical edge's integrated potential difference is exactly the
original spin gradient restricted to this complete component. -/
theorem physical_weight_is_gradient {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T) (e : RealEdge (2 * n) T) :
    vertexPotential σ W (edgeEnds e).2 - vertexPotential σ W (edgeEnds e).1 =
      weight σ W (encodeRealEdge e) := by
  cases e with
  | inl w =>
    have hg := potential_frontier hn hT σ W hW hsub (w.val.1.val + 1) (by omega) w.val.2
    rw [frontier_succ_active w.val.2 w.val.1.isLt w.property] at hg
    change vertexPotential σ W (.gate w.val.1 (gateLeftFin w.val.1.val w.val.2)) -
      vertexPotential σ W (frontier w.val.1.val w.val.2) = _
    rw [hg, potential_frontier hn hT σ W hW hsub _ (by omega), wirePotential_succ]
    change _ = arrival σ W w.val.1.val w.val.2.val
    omega
  | inr i =>
    change outputPotential σ W i.val - vertexPotential σ W (frontier T i) = _
    rw [potential_frontier hn hT σ W hW hsub T (Nat.le_refl T) i]
    unfold outputPotential terminal
    simp only [encodeRealEdge]
    omega


/-- The half-chain boundary changes spin at exactly this actual top bond. -/
def spatialAnchor (n T : ℕ) : Edge (2 * n) T := .original (.top (n - 1))

theorem top_weight_single_anchor {n T : ℕ} (hn : 0 < n)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i))
    (ha : spatialAnchor n T ∈ W) (g : ℕ) (hg : g + 1 < 2 * n) :
    top σ W g = if g + 1 = n then 1 else 0 := by
  have hz : spinGradient actualEnds σ (Edge.original (.top g) : Edge (2 * n) T) =
      if g + 1 = n then 1 else 0 := by
    simp only [spinGradient, actualEnds, bondEnds, hσ g (by omega), hσ (g + 1) hg]
    by_cases hl : n ≤ g
    · have hr : n ≤ g + 1 := by omega
      simp [hl, hr, show g + 1 ≠ n by omega]
    · by_cases hr : n ≤ g + 1
      · have he : g + 1 = n := by omega
        simp [hl, he]
      · simp [hl, hr, show g + 1 ≠ n by omega]
  by_cases he : g + 1 = n
  · have hga : (Edge.original (.top g) : Edge (2 * n) T) ∈ W := by
      have hgn : g = n - 1 := by omega
      simpa only [spatialAnchor, hgn] using ha
    simp only [top, weight, if_pos hga, hz]
  · simp [top, weight, hz, he]

theorem output_potential_half_chain {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T)
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i))
    (ha : spatialAnchor n T ∈ W) (i : ℕ) (hi : i < 2 * n) :
    outputPotential σ W i = outputPotential σ W 0 + (if n ≤ i then 1 else 0) := by
  induction i with
  | zero => simp [show ¬ n ≤ 0 by omega]
  | succ i ih =>
    rw [output_potential_step (by omega) hT (by omega) σ W hW hsub i hi,
      ih (by omega), top_weight_single_anchor (by omega) σ W hσ ha i hi]
    split_ifs <;> omega

noncomputable def componentCutSpin {n T : ℕ} (σ : RawVertex → Bool)
    (W : Finset (Edge (2 * n) T)) (v : Vertex (2 * n) T) : Bool :=
  decide (vertexPotential σ W v = outputPotential σ W 0 + 1)

theorem componentCutSpin_output_left {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T)
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i))
    (ha : spatialAnchor n T ∈ W) (i : Fin (2 * n)) (hi : i.val < n) :
    componentCutSpin σ W (.output i) = false := by
  have he := output_potential_half_chain hn hT σ W hW hsub hσ ha i.val i.isLt
  simp only [if_neg (by omega : ¬ n ≤ i.val), add_zero] at he
  simp [componentCutSpin, vertexPotential, he]

theorem componentCutSpin_output_right {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T)
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i))
    (ha : spatialAnchor n T ∈ W) (i : Fin (2 * n)) (hi : n ≤ i.val) :
    componentCutSpin σ W (.output i) = true := by
  have he := output_potential_half_chain hn hT σ W hW hsub hσ ha i.val i.isLt
  simp only [if_pos hi] at he
  simp [componentCutSpin, vertexPotential, he]

noncomputable def spatialCrossings {n T : ℕ} (W : Finset (Edge (2 * n) T)) :
    Finset (RealEdge (2 * n) T) := (physicalCrossings W).filter spatialEdge

/-- The threshold cut is an actual half-chain cut whose every crossed
nonreference wire belongs to the original contour component. -/
theorem component_spatialCut_subset {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T) :
    spatialCut (componentCutSpin σ W) ⊆ spatialCrossings W := by
  intro e he
  have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hs := (Finset.mem_filter.mp he).2
  have hw : encodeRealEdge e ∈ W := by
    by_contra hnW
    have hz := physical_weight_is_gradient hn hT σ W hW hsub e
    simp only [weight, if_neg hnW] at hz
    have heq : vertexPotential σ W (edgeEnds e).1 = vertexPotential σ W (edgeEnds e).2 := by omega
    apply hm
    simp only [componentCutSpin, heq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hs⟩

/-- Per-component Bell--SWAP capacity. This is a bound on this anchored
complete component's physical nonreference crossings, obtained from its
constructed separating cut; no separation or cut-capacity premise is used. -/
theorem spatial_anchored_component_capacity {n T : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hsub : W ⊆ inventory (2 * n) T)
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i))
    (ha : spatialAnchor n T ∈ W) :
    n ≤ (spatialCrossings W).card := by
  have ht : 2 ≤ T := by omega
  have hc := spatial_real_cut_capacity (by omega : 0 < n) hT (componentCutSpin σ W)
    (componentCutSpin_output_left hn ht σ W hW hsub hσ ha)
    (componentCutSpin_output_right hn ht σ W hW hsub hσ ha)
  exact hc.trans (Finset.card_le_card (component_spatialCut_subset hn ht σ W hW hsub))


theorem boundary_mem_inventory {L T : ℕ} (f : Face L T) {e : Edge L T}
    (he : e ∈ boundary f) : e ∈ inventory L T := by
  by_contra hn
  apply faceCoefficient_ne_zero f e he
  rw [← fan_sum_coefficient]
  apply Finset.sum_eq_zero
  intro k hk
  apply fanCoefficient_support
  intro hmem
  exact hn (triangle_mem_inventory (fanTriangle_mem f k.val (Finset.mem_filter.mp hk).2) hmem)

theorem top_mem_inventory {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T) (hLe : L % 2 = 0)
    (g : ℕ) (hg : g + 1 < L) :
    (Edge.original (.top g) : Edge L T) ∈ inventory L T := by
  obtain ⟨f, hf⟩ := faceKey_surjective hL hT hLe g (topLevel T g) hg (Nat.le_refl _)
  apply boundary_mem_inventory f
  apply (top_mem_boundary_iff f).mpr
  exact Prod.mk.inj hf

theorem spatial_anchor_mem_inventory {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) :
    spatialAnchor n T ∈ inventory (2 * n) T :=
  top_mem_inventory (by omega) hT (by omega) (n - 1) (by omega)

theorem spatial_component_subset_inventory {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W) (ha : spatialAnchor n T ∈ W) :
    W ⊆ inventory (2 * n) T := by
  rcases hW with ⟨a, _, haW⟩
  intro e he
  have hc := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ ((haW _).mp ha)) ((haW e).mp he)
  exact (inventory_invariant σ hc).mp (spatial_anchor_mem_inventory hn hT)

/-- Capacity with all inventory membership discharged from the actual top
anchor and whole-component occurrence. -/
theorem spatial_component_capacity {n T : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    (σ : RawVertex → Bool) (W : Finset (Edge (2 * n) T))
    (hW : occurs actualEnds (triangles (2 * n) T) σ W)
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i))
    (ha : spatialAnchor n T ∈ W) : n ≤ (spatialCrossings W).card :=
  spatial_anchored_component_capacity hn hT σ W hW
    (spatial_component_subset_inventory hn (by omega) σ W hW ha) hσ ha

theorem spatial_anchor_component_exists {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T)
    (σ : RawVertex → Bool)
    (hσ : ∀ i, i < 2 * n → σ (.output i) = decide (n ≤ i)) :
    ∃ W : Finset (Edge (2 * n) T),
      occurs actualEnds (triangles (2 * n) T) σ W ∧ spatialAnchor n T ∈ W := by
  have ha := spatial_anchor_mem_inventory hn hT
  have hm : mixed actualEnds σ (spatialAnchor n T) := by
    have hs : n - 1 + 1 = n := by omega
    simp [mixed, spatialAnchor, actualEnds, bondEnds, hs,
      hσ (n - 1) (by omega), hσ n (by omega), show ¬ n ≤ n - 1 by omega]
  refine ⟨component σ (spatialAnchor n T), component_occurs σ _ ha hm, ?_⟩
  exact Finset.mem_filter.mpr ⟨ha, Relation.EqvGen.refl _⟩

end Research.BrickworkCochain
