import Research.BrickworkFanStokes
import Research.ContourCoverage

/-!
# Boundary flux on actual temporal contour components

This file converts the concrete oriented Stokes identity into physical
left/right flux conservation. It also constructs the complete components
inside a finite inventory, while retaining the infinite raw-coordinate
edge type used for the explicit face formulas.
-/

namespace Research.BrickworkCoverage

open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkFaces
open Research.BrickworkFaceRealization Research.BrickworkFaceIncidence
open Research.BrickworkFanStokes Research.TemporalCore Research.ContourStokes
open scoped BigOperators

noncomputable def siteFlux {L T : ℕ} (σ : RawVertex → Bool) (i : ℕ) (e : Edge L T) : ℤ := by
  classical
  exact if Valid e ∧ realSite e = some i then spinGradient actualEnds σ e else 0

noncomputable def flux {L T : ℕ} (σ : RawVertex → Bool) (i : ℕ)
    (W : Finset (Edge L T)) : ℤ := ∑ e ∈ W, siteFlux σ i e

theorem encodeRealEdge_injective {L T : ℕ} :
    Function.Injective (@encodeRealEdge L T) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have he : a.val.1.val = b.val.1.val ∧ a.val.2.val = b.val.2.val := by
        simpa only [encodeRealEdge, Edge.original.injEq, Bond.arrival.injEq] using h
      congr 1
      apply Subtype.ext
      exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
    | inr b => simp [encodeRealEdge] at h
  | inr a =>
    cases b with
    | inl b => simp [encodeRealEdge] at h
    | inr b =>
      have he : a.val = b.val := by simpa only [encodeRealEdge,
        Edge.original.injEq, Bond.terminal.injEq] using h
      exact congrArg Sum.inr (Fin.ext he)

theorem siteFlux_encoded {L T : ℕ} (σ : RawVertex → Bool) (i : ℕ) (e : RealEdge L T) :
    siteFlux σ i (encodeRealEdge e) =
      if (edgeSite e).val = i then spinGradient actualEnds σ (encodeRealEdge e) else 0 := by
  simp [siteFlux, encodeRealEdge_valid, encodeRealEdge_site]

theorem real_gradient_flux {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool) (e : RealEdge L T) :
    (∑ f : Face L T, faceCoefficient f (encodeRealEdge e)) *
      spinGradient actualEnds σ (encodeRealEdge e) =
      siteFlux σ 0 (encodeRealEdge e) - siteFlux σ (L - 1) (encodeRealEdge e) := by
  rw [sum_faceCoefficient_real hL hT hLe]
  have hi := (edgeSite e).isLt
  have hc : (if (edgeSite e).val + 1 < L then (1 : ℤ) else 0) -
      (if 0 < (edgeSite e).val then 1 else 0) =
      (if (edgeSite e).val = 0 then 1 else 0) -
      (if (edgeSite e).val = L - 1 then 1 else 0) := by
    split_ifs <;> omega
  rw [hc, sub_mul, siteFlux_encoded, siteFlux_encoded]
  simp [ite_mul]

theorem faceCoefficient_invalid {L T : ℕ} (f : Face L T) (e : Edge L T)
    (he : ¬ Valid e) : faceCoefficient f e = 0 := by
  have hm : e ∉ boundary f := fun hm => he (boundary_valid f e hm)
  simp [faceCoefficient, hm]

/-- After imposing only the manuscript's input/output spin conditions,
the complete concrete incidence sum is exactly left minus right flux. -/
theorem global_gradient_flux {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true) (e : Edge L T) :
    (∑ f : Face L T, faceCoefficient f e) * spinGradient actualEnds σ e =
      siteFlux σ 0 e - siteFlux σ (L - 1) e := by
  classical
  by_cases hv : Valid e
  · cases e with
    | diagonal f k => simp [faceCoefficient, siteFlux, realSite]
    | original b =>
      cases b with
      | arrival t i =>
        obtain ⟨w, he, _⟩ := real_valid_decodes hv
          (show realSite (Edge.original (.arrival t i) : Edge L T) = some i from rfl)
        simpa only [he] using real_gradient_flux hL hT hLe σ w
      | terminal i =>
        obtain ⟨w, he, _⟩ := real_valid_decodes hv
          (show realSite (Edge.original (.terminal i) : Edge L T) = some i from rfl)
        simpa only [he] using real_gradient_flux hL hT hLe σ w
      | bottom i =>
        have hi : i + 1 < L := hv
        have hz : spinGradient actualEnds σ (.original (.bottom i) : Edge L T) = 0 := by
          simp [spinGradient, actualEnds, bondEnds, hbottom i (by omega), hbottom (i + 1) hi]
        simp [hz, siteFlux, realSite]
      | top i =>
        have hi : i + 1 < L := hv
        have hz : spinGradient actualEnds σ (.original (.top i) : Edge L T) = 0 := by
          simp [spinGradient, actualEnds, bondEnds, htop i (by omega), htop (i + 1) hi]
        simp [hz, siteFlux, realSite]
  · have hz : (∑ f : Face L T, faceCoefficient f e) = 0 := by
      exact Finset.sum_eq_zero (fun f _ => faceCoefficient_invalid f e hv)
    simp [hz, siteFlux, hv]

/-- Every complete actual component has equal signed left/right flux.
No separation, coverage, or incidence hypothesis remains. -/
theorem component_flux_conservation {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W) :
    flux σ 0 W = flux σ (L - 1) W := by
  have hs := actual_component_stokes σ W hW
  simp_rw [global_gradient_flux hL hT hLe σ hbottom htop] at hs
  rw [Finset.sum_sub_distrib] at hs
  exact sub_eq_zero.mp hs

theorem positive_flux_anchor {L T i : ℕ} (σ : RawVertex → Bool) (W : Finset (Edge L T))
    (h : 0 < flux σ i W) :
    ∃ e : RealEdge L T, encodeRealEdge e ∈ W ∧ (edgeSite e).val = i ∧
      0 < spinGradient actualEnds σ (encodeRealEdge e) := by
  classical
  have hex : ∃ a ∈ W, 0 < siteFlux σ i a := by
    by_contra hn
    have hn' : ∀ a ∈ W, siteFlux σ i a ≤ 0 := by
      intro a ha
      by_contra hp
      exact hn ⟨a, ha, lt_of_not_ge hp⟩
    exact (not_lt_of_ge (Finset.sum_nonpos hn')) h
  obtain ⟨a, ha, hp⟩ := hex
  by_cases hv : Valid a ∧ realSite a = some i
  · obtain ⟨e, he, hi⟩ := real_valid_decodes hv.1 hv.2
    refine ⟨e, ?_, hi, ?_⟩
    · simpa only [he] using ha
    · simpa only [siteFlux, if_pos hv, he] using hp
  · simp [siteFlux, hv] at hp

/-- Positive-flux components automatically possess both physical boundary
anchors and therefore satisfy the per-component temporal capacity bound. -/
theorem positive_component_capacity {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true)
    (W : Finset (Edge L T)) (hW : occurs actualEnds (triangles L T) σ W)
    (hp : 0 < flux σ 0 W) : L ≤ (physicalCrossings W).card := by
  have hr : 0 < flux σ (L - 1) W :=
    (component_flux_conservation hL hT hLe σ hbottom htop W hW) ▸ hp
  obtain ⟨a, ha, hl, _⟩ := positive_flux_anchor σ W hp
  obtain ⟨b, hb, hr, _⟩ := positive_flux_anchor σ W hr
  exact temporal_physical_component_capacity actualEnds σ W hW a b ha hb hl hr

noncomputable def inventory (L T : ℕ) : Finset (Edge L T) := by
  classical
  exact (Finset.univ.image encodeRealEdge) ∪ (triangles L T).biUnion id

theorem real_mem_inventory {L T : ℕ} (e : RealEdge L T) : encodeRealEdge e ∈ inventory L T := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)

theorem triangle_mem_inventory {L T : ℕ} {tri : Finset (Edge L T)}
    (ht : tri ∈ triangles L T) {e : Edge L T} (he : e ∈ tri) : e ∈ inventory L T := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨tri, ht, he⟩)

theorem inventory_invariant {L T : ℕ} (σ : RawVertex → Bool) {a b : Edge L T}
    (h : Relation.EqvGen (triangleAdjacent actualEnds (triangles L T) σ) a b) :
    a ∈ inventory L T ↔ b ∈ inventory L T := by
  induction h with
  | rel a b h =>
    rcases h with ⟨_, _, _, tri, ht, ha, hb⟩
    exact ⟨fun _ => triangle_mem_inventory ht hb, fun _ => triangle_mem_inventory ht ha⟩
  | refl a => exact Iff.rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def component {L T : ℕ} (σ : RawVertex → Bool) (a : Edge L T) : Finset (Edge L T) := by
  classical
  exact (inventory L T).filter
    (fun e => Relation.EqvGen (triangleAdjacent actualEnds (triangles L T) σ) a e)

theorem component_occurs {L T : ℕ} (σ : RawVertex → Bool) (a : Edge L T)
    (ha : a ∈ inventory L T) (hma : mixed actualEnds σ a) :
    occurs actualEnds (triangles L T) σ (component σ a) := by
  classical
  refine ⟨a, hma, ?_⟩
  intro e
  simp only [component, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨(inventory_invariant σ h).mp ha, h⟩⟩

noncomputable def siteEdges {L T : ℕ} (i : Fin L) : Finset (Edge L T) := by
  classical
  exact ((Finset.univ : Finset (Fin T)).filter (fun t => active L t.val i.val)).image
    (fun t => .original (.arrival t.val i.val)) ∪ {.original (.terminal i.val)}

theorem mem_siteEdges_iff {L T : ℕ} (i : Fin L) (e : Edge L T) :
    e ∈ siteEdges (T := T) i ↔ Valid e ∧ realSite e = some i.val := by
  classical
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
      exact ⟨⟨t.isLt, i.isLt, (Finset.mem_filter.mp ht).2⟩, rfl⟩
    · have he' := Finset.mem_singleton.mp he
      subst e
      exact ⟨i.isLt, rfl⟩
  · rintro ⟨hv, hs⟩
    obtain ⟨w, he, hi⟩ := real_valid_decodes hv hs
    rw [← he]
    cases w with
    | inl w =>
      have hi' : w.val.2 = i := Fin.ext hi
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨w.val.1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hi']; exact w.property⟩
      · simp [encodeRealEdge, hi']
    | inr j =>
      have hj : j = i := Fin.ext hi
      subst j
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem siteEdges_subset_inventory {L T : ℕ} (i : Fin L) :
    siteEdges (T := T) i ⊆ inventory L T := by
  intro e he
  have hv := (mem_siteEdges_iff i e).mp he
  obtain ⟨w, hw, _⟩ := real_valid_decodes hv.1 hv.2
  simpa only [hw] using real_mem_inventory w

theorem inventory_flux_eq_site_sum {L T : ℕ} (σ : RawVertex → Bool) (i : Fin L) :
    flux σ i.val (inventory L T) =
      ∑ e ∈ siteEdges (T := T) i, spinGradient actualEnds σ e := by
  classical
  have hs : (∑ e ∈ siteEdges (T := T) i, siteFlux σ i.val e) =
      ∑ e ∈ inventory L T, siteFlux σ i.val e := by
    apply Finset.sum_subset (siteEdges_subset_inventory i)
    intro e _ he
    have hz : ¬ (Valid e ∧ realSite e = some i.val) :=
      fun hz => he ((mem_siteEdges_iff i e).mpr hz)
    simp [siteFlux, hz]
  rw [flux, ← hs]
  apply Finset.sum_congr rfl
  intro e he
  simp [siteFlux, (mem_siteEdges_iff i e).mp he]

theorem arrival_gradient_increment {L T : ℕ} (σ : RawVertex → Bool) (i : Fin L) (t : Fin T) :
    (if active L t.val i.val then
      spinGradient actualEnds σ (.original (.arrival t.val i.val) : Edge L T) else 0) =
      bit σ (rawFrontier L (t.val + 1) i.val) - bit σ (rawFrontier L t.val i.val) := by
  have hcur := rawFrontier_embeds (T := T) (Nat.le_of_lt t.isLt) i
  have hnext := rawFrontier_embeds (T := T) (by omega : t.val + 1 ≤ T) i
  rw [hnext]
  by_cases ha : active L t.val i.val
  · rw [if_pos ha, frontier_succ_active i t.isLt ha]
    rfl
  · rw [if_neg ha, frontier_succ_inactive i t.isLt ha, ← hcur]
    simp

theorem sum_fin_increments (n : ℕ) (f : ℕ → ℤ) :
    (∑ t : Fin n, (f (t.val + 1) - f t.val)) = f n - f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change f 1 - f 0 + (∑ t : Fin n,
      ((fun u => f (u + 1)) (t.val + 1) - (fun u => f (u + 1)) t.val)) = _
    rw [ih (fun u => f (u + 1))]
    dsimp
    ring

/-- The actual physical wire gradient on each site telescopes from its
reference input to its final output, including every idle endpoint layer. -/
theorem site_sum_gradient {L T : ℕ} (σ : RawVertex → Bool) (i : Fin L) :
    (∑ e ∈ siteEdges (T := T) i, spinGradient actualEnds σ e) =
      bit σ (.output i.val) - bit σ (.input i.val) := by
  classical
  let arrivals := (Finset.univ : Finset (Fin T)).filter (fun t => active L t.val i.val)
  let enc := fun t : Fin T => (Edge.original (.arrival t.val i.val) : Edge L T)
  have hinj : Function.Injective enc := by
    intro a b h
    apply Fin.ext
    simpa only [enc, Edge.original.injEq, Bond.arrival.injEq, and_true] using h
  have hd : Disjoint (arrivals.image enc) {.original (.terminal i.val)} := by
    apply Finset.disjoint_left.mpr
    intro e he ht
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp he
    have ht := Finset.mem_singleton.mp ht
    have := he.trans ht
    simp [enc] at this
  change (∑ e ∈ arrivals.image enc ∪ {.original (.terminal i.val)},
    spinGradient actualEnds σ e) = _
  rw [Finset.sum_union hd, Finset.sum_singleton,
    Finset.sum_image (fun a _ b _ h => hinj h)]
  change (∑ t ∈ arrivals, spinGradient actualEnds σ (enc t)) + _ = _
  simp only [arrivals, enc, Finset.sum_filter]
  simp_rw [arrival_gradient_increment σ i]
  rw [sum_fin_increments T (fun t => bit σ (rawFrontier L t i.val))]
  simp only [spinGradient, actualEnds, bondEnds, rawFrontier, if_true, bit]
  ring

/-- Exact total signed flux, proved from the original physical wire
inventory rather than from a topological boundary premise. -/
theorem inventory_flux {L T : ℕ} (σ : RawVertex → Bool) (i : Fin L) :
    flux σ i.val (inventory L T) = bit σ (.output i.val) - bit σ (.input i.val) :=
  (inventory_flux_eq_site_sum σ i).trans (site_sum_gradient σ i)

theorem inventory_left_flux_one {L T : ℕ} (hL : 0 < L) (σ : RawVertex → Bool)
    (hbottom : σ (.input 0) = false) (htop : σ (.output 0) = true) :
    flux σ 0 (inventory L T) = 1 := by
  have h := inventory_flux (T := T) σ ⟨0, hL⟩
  simpa only [bit, hbottom, htop, Bool.false_eq_true, ↓reduceIte,
    sub_zero] using h

theorem siteFlux_zero_of_unmixed {L T : ℕ} (σ : RawVertex → Bool) (i : ℕ) (e : Edge L T)
    (he : ¬ mixed actualEnds σ e) : siteFlux σ i e = 0 := by
  have hz := (spinGradient_eq_zero_iff actualEnds σ e).mpr he
  simp [siteFlux, hz]

/-- Every boundary-conditioned assignment contains an actual complete
component with positive signed flux at both side boundaries. Its physical
capacity is derived in the same theorem. There is no coverage premise. -/
theorem temporal_positive_component_exists {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true) :
    ∃ W : Finset (Edge L T), occurs actualEnds (triangles L T) σ W ∧
      W ⊆ inventory L T ∧ 0 < flux σ 0 W ∧ 0 < flux σ (L - 1) W ∧
      L ≤ (physicalCrossings W).card := by
  classical
  have htotal : 0 < ∑ e ∈ inventory L T, siteFlux σ 0 e := by
    change 0 < flux σ 0 (inventory L T)
    rw [inventory_left_flux_one (by omega) σ (hbottom 0 (by omega)) (htop 0 (by omega))]
    norm_num
  obtain ⟨W, hW, hsub, hl, hr⟩ :=
    Research.ContourCoverage.exists_balanced_positive_component
      (inventory L T) actualEnds (triangles L T) σ
      (fun tri ht e he => triangle_mem_inventory ht he)
      (siteFlux σ 0) (siteFlux σ (L - 1))
      (fun e _ he => siteFlux_zero_of_unmixed σ 0 e he) htotal
      (fun W hW => component_flux_conservation hL hT hLe σ hbottom htop W hW)
  exact ⟨W, hW, hsub, hl, hr,
    positive_component_capacity hL hT hLe σ hbottom htop W hW hl⟩

theorem positive_gradient_signs {L T : ℕ} (σ : RawVertex → Bool) (e : Edge L T)
    (he : 0 < spinGradient actualEnds σ e) :
    σ (actualEnds e).1 = false ∧ σ (actualEnds e).2 = true := by
  cases h₁ : σ (actualEnds e).1 <;> cases h₂ : σ (actualEnds e).2 <;>
    simp_all [spinGradient]

/-- The positive component has actual left and right circuit-wire
anchors, with the prescribed negative-to-positive physical orientation. -/
theorem temporal_anchored_capacity_coverage {L T : ℕ} (hL : 4 ≤ L) (hT : 2 ≤ T)
    (hLe : L % 2 = 0) (σ : RawVertex → Bool)
    (hbottom : ∀ i, i < L → σ (.input i) = false)
    (htop : ∀ i, i < L → σ (.output i) = true) :
    ∃ W : Finset (Edge L T), ∃ a b : RealEdge L T,
      occurs actualEnds (triangles L T) σ W ∧
      encodeRealEdge a ∈ W ∧ encodeRealEdge b ∈ W ∧
      (edgeSite a).val = 0 ∧ (edgeSite b).val = L - 1 ∧
      σ (actualEnds (encodeRealEdge a)).1 = false ∧
      σ (actualEnds (encodeRealEdge a)).2 = true ∧
      L ≤ (physicalCrossings W).card := by
  obtain ⟨W, hW, _, hl, hr, hc⟩ := temporal_positive_component_exists hL hT hLe σ hbottom htop
  obtain ⟨a, ha, hla, hga⟩ := positive_flux_anchor σ W hl
  obtain ⟨b, hb, hrb, _⟩ := positive_flux_anchor σ W hr
  have hsign := positive_gradient_signs σ (encodeRealEdge a) hga
  exact ⟨W, a, b, hW, ha, hb, hla, hrb, hsign.1, hsign.2, hc⟩

end Research.BrickworkCoverage
