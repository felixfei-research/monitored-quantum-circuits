import Research.BrickworkMasks
import Research.BrickworkWireEquiv
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

/-!
# Concrete finite brickwork wire geometry

The actual gate rows use the alternating nearest-neighbour matchings.
Edges are indexed by their arrival at a gate, together with the terminal
output intervals. Idle endpoint layers create no new vertex or edge.
This is the complete potential-wire graph before measurements erase bonds.

The temporal capacity proof uses the actual edge-disjoint physical site
routes. It needs neither a matrix-rank surrogate nor a capacity premise.
-/

namespace Research.BrickworkGeometry

open Research.BrickworkMasks Research.BrickworkWireEquiv Research.TemporalCore

/-- Left site of the gate acting on site i at zero-based layer t. -/
def gateLeft (t i : ℕ) : ℕ := if i % 2 = t % 2 then i else i - 1

theorem gateLeft_le (t i : ℕ) : gateLeft t i ≤ i := by
  unfold gateLeft
  split_ifs <;> omega

/-- The active-slot convention really selects the two outputs of the
alternating matching gates on an even chain. -/
theorem active_gate_valid {n t i : ℕ} (hi : i < 2 * n)
    (ha : active (2 * n) t i) :
    gateLeft t i % 2 = t % 2 ∧ gateLeft t i + 1 < 2 * n ∧
      (i = gateLeft t i ∨ i = gateLeft t i + 1) := by
  unfold gateLeft active at *
  split_ifs <;> omega

/-- The actual nearest-neighbour SWAP matching, with idle endpoints fixed. -/
def swapNat (L t i : ℕ) : ℕ :=
  if active L t i then if i % 2 = t % 2 then i + 1 else i - 1 else i

theorem swapNat_lt {n t i : ℕ} (hi : i < 2 * n) :
    swapNat (2 * n) t i < 2 * n := by
  unfold swapNat active
  split_ifs <;> omega

theorem swapNat_involutive {n t i : ℕ} (hi : i < 2 * n) :
    swapNat (2 * n) t (swapNat (2 * n) t i) = i := by
  unfold swapNat active
  split_ifs <;> omega

theorem swapNat_active {n t i : ℕ} (hi : i < 2 * n) :
    active (2 * n) t (swapNat (2 * n) t i) ↔ active (2 * n) t i := by
  unfold swapNat active
  split_ifs <;> omega

theorem swapNat_gateLeft (L t i : ℕ) :
    gateLeft t (swapNat L t i) = gateLeft t i := by
  unfold swapNat active gateLeft
  split_ifs <;> omega

def swapPerm (n t : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun i := ⟨swapNat (2 * n) t i.val, swapNat_lt i.isLt⟩
  invFun i := ⟨swapNat (2 * n) t i.val, swapNat_lt i.isLt⟩
  left_inv i := Fin.ext (swapNat_involutive i.isLt)
  right_inv i := Fin.ext (swapNat_involutive i.isLt)

/-- Routing after s alternating SWAP layers, beginning with shifted layer1
after the Bell-creating full layer0. -/
def swapRoute (n : ℕ) : ℕ → Equiv.Perm (Fin (2 * n))
  | 0 => Equiv.refl _
  | s + 1 => (swapRoute n s).trans (swapPerm n (s + 1))

def evenPosition (s i : ℕ) : ℕ := if s ≤ i then i - s else s - i - 1

theorem evenPosition_step {n s i : ℕ} (hi : i < 2 * n) (he : i % 2 = 0)
    (hs : s + 1 < n) :
    swapNat (2 * n) (s + 1) (evenPosition s i) = evenPosition (s + 1) i := by
  unfold evenPosition swapNat active
  split_ifs <;> omega

theorem swapRoute_even {n s : ℕ} (i : Fin (2 * n)) (he : i.val % 2 = 0)
    (hs : s < n) : (swapRoute n s i).val = evenPosition s i.val := by
  induction s with
  | zero => simp [swapRoute, evenPosition]
  | succ s ih =>
    change swapNat (2 * n) (s + 1) (swapRoute n s i).val = _
    rw [ih (by omega)]
    exact evenPosition_step i.isLt he hs

theorem swapNat_reflection {n t i : ℕ} (hi : i < 2 * n) :
    swapNat (2 * n) t (2 * n - 1 - i) = 2 * n - 1 - swapNat (2 * n) t i := by
  unfold swapNat active
  split_ifs <;> omega

def reflect (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * n - 1 - i.val, by omega⟩

theorem swapRoute_reflection {n s : ℕ} (i : Fin (2 * n)) :
    (swapRoute n s (reflect n i)).val = 2 * n - 1 - (swapRoute n s i).val := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change swapNat (2 * n) (s + 1) (swapRoute n s (reflect n i)).val =
      2 * n - 1 - swapNat (2 * n) (s + 1) (swapRoute n s i).val
    rw [ih, swapNat_reflection (swapRoute n s i).isLt]

/-- Every initially even Bell endpoint occupies the left half after n−1
SWAP layers; this is the closed all-size trajectory, including its idle
boundary step. -/
theorem swapRoute_even_left {n : ℕ} (hn : 0 < n) (i : Fin (2 * n))
    (he : i.val % 2 = 0) : (swapRoute n (n - 1) i).val < n := by
  rw [swapRoute_even i he (by omega)]
  unfold evenPosition
  split_ifs <;> omega

theorem swapRoute_odd_right {n : ℕ} (hn : 0 < n) (i : Fin (2 * n))
    (ho : i.val % 2 = 1) : n ≤ (swapRoute n (n - 1) i).val := by
  have he : (reflect n i).val % 2 = 0 := by
    change (2 * n - 1 - i.val) % 2 = 0
    have hbound := i.isLt
    omega
  have hleft := swapRoute_even_left hn (reflect n i) he
  rw [swapRoute_reflection] at hleft
  have hbound := (swapRoute n (n - 1) i).isLt
  omega

def gateLeftFin {L : ℕ} (t : ℕ) (i : Fin L) : Fin L :=
  ⟨gateLeft t i.val, lt_of_le_of_lt (gateLeft_le t i.val) i.isLt⟩

/-- The redundant unused gate coordinates do not create any wire. Actual
incidences below select only valid matching gates. -/
inductive Vertex (L T : ℕ) where
  | input : Fin L → Vertex L T
  | gate : Fin T → Fin L → Vertex L T
  | output : Fin L → Vertex L T
  deriving DecidableEq, Fintype

/-- The most recent physical vertex on each site, starting at its reference
input. An idle endpoint retains its previous vertex exactly. -/
def frontier {L T : ℕ} : ℕ → Fin L → Vertex L T
  | 0, i => .input i
  | t + 1, i =>
      if ht : t < T then
        if active L t i.val then .gate ⟨t, ht⟩ (gateLeftFin t i)
        else frontier t i
      else .output i

theorem frontier_zero {L T : ℕ} (i : Fin L) :
    frontier (L := L) (T := T) 0 i = .input i := rfl

theorem frontier_succ_active {L T t : ℕ} (i : Fin L)
    (ht : t < T) (ha : active L t i.val) :
    frontier (L := L) (T := T) (t + 1) i = .gate ⟨t, ht⟩ (gateLeftFin t i) := by
  simp [frontier, ht, ha]

theorem frontier_succ_inactive {L T t : ℕ} (i : Fin L)
    (ht : t < T) (ha : ¬ active L t i.val) :
    frontier (L := L) (T := T) (t + 1) i = frontier t i := by
  simp [frontier, ht, ha]

/-- Every active gate input is one physical wire interval; there is also
one final interval per site. Reference bonds are the first arrivals. -/
abbrev RealEdge (L T : ℕ) := Wire L T ⊕ Fin L

def edgeSite {L T : ℕ} : RealEdge L T → Fin L
  | .inl w => w.val.2
  | .inr i => i

def edgeEnds {L T : ℕ} : RealEdge L T → Vertex L T × Vertex L T
  | .inl w =>
      (frontier w.val.1.val w.val.2,
        .gate w.val.1 (gateLeftFin w.val.1.val w.val.2))
  | .inr i => (frontier T i, .output i)

noncomputable def realCut {L T : ℕ} (σ : Vertex L T → Bool) : Finset (RealEdge L T) := by
  classical
  exact Finset.univ.filter (mixed edgeEnds σ)

/-- A constant colour on all real edges of a physical site is transported
from its input to every chronological frontier, including idle layers. -/
theorem site_colour_transport {L T : ℕ} (σ : Vertex L T → Bool) (i : Fin L)
    (h : ∀ e : RealEdge L T, edgeSite e = i → ¬ mixed edgeEnds σ e) :
    ∀ t, t ≤ T → σ (frontier t i) = σ (.input i) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht' : t < T := by omega
    by_cases ha : active L t i.val
    · let w : Wire L T := ⟨(⟨t, ht'⟩, i), ha⟩
      have he := h (.inl w) rfl
      have he' : σ (frontier t i) = σ (.gate ⟨t, ht'⟩ (gateLeftFin t i)) :=
        not_ne_iff.mp he
      rw [frontier_succ_active i ht' ha, ← he']
      exact ih (by omega)
    · rw [frontier_succ_inactive i ht' ha]
      exact ih (by omega)

/-- Every differently coloured input/output pair has an actual mixed wire
on its own site route. No assumption about planar interfaces enters. -/
theorem site_has_cut_edge {L T : ℕ} (σ : Vertex L T → Bool) (i : Fin L)
    (hi : σ (.input i) ≠ σ (.output i)) :
    ∃ e ∈ realCut σ, edgeSite e = i := by
  classical
  by_contra hn
  have h : ∀ e : RealEdge L T, edgeSite e = i → ¬ mixed edgeEnds σ e := by
    intro e he hm
    exact hn ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, he⟩
  have hf := site_colour_transport σ i h T le_rfl
  have he : σ (frontier T i) = σ (.output i) := not_ne_iff.mp (h (.inr i) rfl)
  exact hi (hf.symm.trans he)

/-- All-size temporal cut capacity on the actual potential-wire graph.
The L physical site routes have disjoint edge labels even when they share
gate vertices, so their cut edges cannot be counted twice. -/
theorem temporal_real_cut_capacity {L T : ℕ} (σ : Vertex L T → Bool)
    (hboundary : ∀ i : Fin L, σ (.input i) ≠ σ (.output i)) :
    L ≤ (realCut σ).card := by
  classical
  have hs : (Finset.univ : Finset (Fin L)) ⊆ (realCut σ).image edgeSite := by
    intro i _
    obtain ⟨e, he, hei⟩ := site_has_cut_edge σ i (hboundary i)
    exact Finset.mem_image.mpr ⟨e, he, hei⟩
  have hc := (Finset.card_le_card hs).trans (Finset.card_image_le)
  simpa using hc

/-- The Bell--SWAP witness stops swapping after n−1 shifted-first layers.
Every later actual circuit gate is assigned the identity. -/
def certificateRoute (n t : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  swapRoute n (min t (n - 1))

theorem certificateRoute_zero (n : ℕ) : certificateRoute n 0 = Equiv.refl _ := by
  simp [certificateRoute, swapRoute]

theorem certificateRoute_terminal {n T : ℕ} (hT : n ≤ T) :
    certificateRoute n (T - 1) = swapRoute n (n - 1) := by
  unfold certificateRoute
  rw [Nat.min_eq_right (by omega)]

/-- A SWAP permutes only the two ports of the SAME actual gate. Idle
endpoints are fixed. Thus it preserves that layer's frontier vertex. -/
theorem frontier_swap {n T t : ℕ} (ht : t < T) (i : Fin (2 * n)) :
    frontier (T := T) (t + 1) (swapPerm n t i) = frontier (t + 1) i := by
  by_cases ha : active (2 * n) t i.val
  · have ha' : active (2 * n) t (swapPerm n t i).val :=
      (swapNat_active i.isLt).mpr ha
    rw [frontier_succ_active _ ht ha', frontier_succ_active _ ht ha]
    congr 1
    apply Fin.ext
    exact swapNat_gateLeft _ _ _
  · have hi : swapPerm n t i = i := by
      apply Fin.ext
      simp [swapPerm, swapNat, ha]
    rw [hi]

theorem certificate_frontier_step {n T t : ℕ} (ht : t + 1 < T)
    (i : Fin (2 * n)) :
    frontier (T := T) (t + 2) (certificateRoute n (t + 1) i) =
      frontier (t + 2) (certificateRoute n t i) := by
  by_cases h : t + 1 < n
  · have hm : min t (n - 1) = t := Nat.min_eq_left (by omega)
    have hm' : min (t + 1) (n - 1) = t + 1 := Nat.min_eq_left (by omega)
    simp only [certificateRoute, hm, hm', swapRoute, Equiv.trans_apply]
    exact frontier_swap ht _
  · have hm : min t (n - 1) = n - 1 := Nat.min_eq_right (by omega)
    have hm' : min (t + 1) (n - 1) = n - 1 := Nat.min_eq_right (by omega)
    simp only [certificateRoute, hm, hm']

/-- Reference input bonds are absent from the spatial product-input graph.
All later gate arrivals and terminal output intervals are real bonds. -/
def spatialEdge {L T : ℕ} : RealEdge L T → Prop
  | .inl w => 0 < w.val.1.val
  | .inr _ => True

noncomputable def spatialCut {L T : ℕ} (σ : Vertex L T → Bool) : Finset (RealEdge L T) := by
  classical
  exact (realCut σ).filter spatialEdge

/-- Label of the routed initial Bell endpoint occupying a physical wire.
The inverse permutation makes each wire belong to exactly one packet. -/
def edgePacket {n T : ℕ} : RealEdge (2 * n) T → Fin (2 * n)
  | .inl w => (certificateRoute n (w.val.1.val - 1)).symm w.val.2
  | .inr i => (certificateRoute n (T - 1)).symm i

def packetPair {n : ℕ} (i : Fin (2 * n)) : Fin n := ⟨i.val / 2, by omega⟩

/-- If a routed Bell endpoint meets no mixed spatial wire, its output
colour equals its common Bell-creating first gate colour. -/
theorem packet_colour_transport {n T : ℕ} (hT : 0 < T)
    (σ : Vertex (2 * n) T → Bool) (i : Fin (2 * n))
    (h : ∀ e : RealEdge (2 * n) T,
      spatialEdge e → edgePacket e = i → ¬ mixed edgeEnds σ e) :
    σ (.output (certificateRoute n (T - 1) i)) = σ (frontier 1 i) := by
  have hr : ∀ t, t < T →
      σ (frontier (t + 1) (certificateRoute n t i)) = σ (frontier 1 i) := by
    intro t
    induction t with
    | zero => intro _; simp [certificateRoute_zero]
    | succ t ih =>
      intro ht
      rw [show t + 1 + 1 = t + 2 by omega, certificate_frontier_step ht i]
      let k := certificateRoute n t i
      by_cases ha : active (2 * n) (t + 1) k.val
      · let w : Wire (2 * n) T := ⟨(⟨t + 1, ht⟩, k), ha⟩
        have he : edgePacket (.inl w) = i := by
          simp only [edgePacket, w, Nat.add_sub_cancel, k, Equiv.symm_apply_apply]
        have hc : σ (frontier (t + 1) k) =
            σ (.gate ⟨t + 1, ht⟩ (gateLeftFin (t + 1) k)) :=
          not_ne_iff.mp (h (.inl w) (by change 0 < t + 1; omega) he)
        rw [show t + 2 = (t + 1) + 1 by omega, frontier_succ_active k ht ha, ← hc]
        exact ih (by omega)
      · rw [show t + 2 = (t + 1) + 1 by omega, frontier_succ_inactive k ht ha]
        exact ih (by omega)
  have hf := hr (T - 1) (by omega)
  rw [Nat.sub_add_cancel hT] at hf
  let k := certificateRoute n (T - 1) i
  have he : edgePacket (.inr k : RealEdge (2 * n) T) = i :=
    (certificateRoute n (T - 1)).symm_apply_apply i
  have hc : σ (frontier T k) = σ (.output k) :=
    not_ne_iff.mp (h (.inr k) trivial he)
  exact hc.symm.trans hf

def evenEndpoint {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by omega⟩
def oddEndpoint {n : ℕ} (j : Fin n) : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩

theorem first_gate_pair {n T : ℕ} (hT : 0 < T) (j : Fin n) :
    frontier (T := T) 1 (evenEndpoint j) = frontier 1 (oddEndpoint j) := by
  have he : active (2 * n) 0 (evenEndpoint j).val := Or.inl rfl
  have ho : active (2 * n) 0 (oddEndpoint j).val := Or.inl rfl
  rw [show 1 = 0 + 1 from rfl, frontier_succ_active _ hT he,
    frontier_succ_active _ hT ho]
  congr 1
  apply Fin.ext
  simp [gateLeftFin, gateLeft, evenEndpoint, oddEndpoint]

/-- Each initial Bell pair must meet a different spatial cut edge, because
the SWAP routing sends its two endpoints to opposite output halves. -/
theorem pair_has_spatial_cut_edge {n T : ℕ} (hn : 0 < n) (hT : n ≤ T)
    (σ : Vertex (2 * n) T → Bool)
    (hleft : ∀ i : Fin (2 * n), i.val < n → σ (.output i) = false)
    (hright : ∀ i : Fin (2 * n), n ≤ i.val → σ (.output i) = true)
    (j : Fin n) :
    ∃ e ∈ spatialCut σ, packetPair (edgePacket e) = j := by
  classical
  by_contra hncut
  have hc : ∀ e : RealEdge (2 * n) T,
      spatialEdge e → packetPair (edgePacket e) = j → ¬ mixed edgeEnds σ e := by
    intro e hs hp hm
    apply hncut
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hs⟩, hp⟩
  have hePair : packetPair (evenEndpoint j) = j := by
    apply Fin.ext
    simp [packetPair, evenEndpoint]
  have hoPair : packetPair (oddEndpoint j) = j := by
    apply Fin.ext
    change (2 * j.val + 1) / 2 = j.val
    omega
  have he := packet_colour_transport (by omega : 0 < T) σ (evenEndpoint j)
    (fun e hs hp => hc e hs (by rw [hp, hePair]))
  have ho := packet_colour_transport (by omega : 0 < T) σ (oddEndpoint j)
    (fun e hs hp => hc e hs (by rw [hp, hoPair]))
  have hl : (certificateRoute n (T - 1) (evenEndpoint j)).val < n := by
    rw [certificateRoute_terminal hT]
    exact swapRoute_even_left hn _ (by simp [evenEndpoint])
  have hr : n ≤ (certificateRoute n (T - 1) (oddEndpoint j)).val := by
    rw [certificateRoute_terminal hT]
    exact swapRoute_odd_right hn _ (by simp [oddEndpoint])
  rw [hleft _ hl] at he
  rw [hright _ hr] at ho
  rw [first_gate_pair (by omega : 0 < T) j] at he
  exact Bool.false_ne_true (he.trans ho.symm)

/-- The manuscript's spatial Bell--SWAP cut-capacity lower bound, proved
directly for the actual potential graph at every even chain size and every
T≥L/2. Reference bonds are not counted in this spatial graph. -/
theorem spatial_real_cut_capacity {n T : ℕ} (hn : 0 < n) (hT : n ≤ T)
    (σ : Vertex (2 * n) T → Bool)
    (hleft : ∀ i : Fin (2 * n), i.val < n → σ (.output i) = false)
    (hright : ∀ i : Fin (2 * n), n ≤ i.val → σ (.output i) = true) :
    n ≤ (spatialCut σ).card := by
  classical
  have hs : (Finset.univ : Finset (Fin n)) ⊆
      (spatialCut σ).image (fun e => packetPair (edgePacket e)) := by
    intro j _
    obtain ⟨e, he, hp⟩ := pair_has_spatial_cut_edge hn hT σ hleft hright j
    exact Finset.mem_image.mpr ⟨e, he, hp⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  simpa using hc

/-- The recursive physical frontier is exactly the last active departure
vertex selected by the measurement-interval owner map. -/
theorem frontier_at_owner {L T t : ℕ} (ht : t < T) (i : Fin L) :
    frontier (T := T) (t + 1) i =
      .gate ⟨ownerTime L t i.val,
        lt_of_le_of_lt (ownerTime_le L t i.val) ht⟩
        (gateLeftFin (ownerTime L t i.val) i) := by
  by_cases ha : active L t i.val
  · simp [frontier_succ_active i ht ha, ownerTime, ha]
  · have hpos : 0 < t := by
      unfold active at ha
      omega
    have hp : active L (t - 1) i.val := by
      have h := ownerTime_active L t i.val
      simpa [ownerTime, ha] using h
    rw [frontier_succ_inactive i ht ha]
    have he := frontier_succ_active (T := T) (t := t - 1) i (by omega) hp
    simp only [Nat.sub_add_cancel hpos] at he
    rw [he]
    simp [ownerTime, ha]

/-- The departure-indexed graph has precisely the next active gate, or the
actual output, as each outgoing wire's target. -/
def departureEnds {L T : ℕ} (hT : 0 < T) : DepartureEdge L T → Vertex L T × Vertex L T
  | .inl i => (.input i, .gate ⟨0, hT⟩ (gateLeftFin 0 i))
  | .inr w =>
      (.gate w.val.1 (gateLeftFin w.val.1.val w.val.2),
        if hn : nextTime L w.val.1.val w.val.2.val < T then
          .gate ⟨nextTime L w.val.1.val w.val.2.val, hn⟩
            (gateLeftFin (nextTime L w.val.1.val w.val.2.val) w.val.2)
        else .output w.val.2)

theorem frontier_before_next {L T : ℕ} (w : Wire L T)
    (hn : nextTime L w.val.1.val w.val.2.val < T) :
    frontier (T := T) (nextTime L w.val.1.val w.val.2.val) w.val.2 =
      .gate w.val.1 (gateLeftFin w.val.1.val w.val.2) := by
  have hpos : 0 < nextTime L w.val.1.val w.val.2.val :=
    lt_of_le_of_lt (Nat.zero_le _) (lt_nextTime L w.val.1.val w.val.2.val)
  rw [show nextTime L w.val.1.val w.val.2.val =
    (nextTime L w.val.1.val w.val.2.val - 1) + 1 by omega,
    frontier_at_owner (by omega)]
  have ho := owner_before_next w.property
  congr 1
  · exact Fin.ext ho
  · apply Fin.ext
    exact congrArg (fun t => gateLeft t w.val.2.val) ho

theorem frontier_terminal_source {L T : ℕ} (hT : 0 < T) (w : Wire L T)
    (hn : T ≤ nextTime L w.val.1.val w.val.2.val) :
    frontier (T := T) T w.val.2 = .gate w.val.1 (gateLeftFin w.val.1.val w.val.2) := by
  have he := frontier_at_owner (T := T) (t := T - 1) (by omega) w.val.2
  simp only [Nat.sub_add_cancel hT] at he
  rw [he]
  have ho := owner_terminal w.val.1.isLt w.property hn
  congr 1
  · exact Fin.ext ho
  · apply Fin.ext
    exact congrArg (fun t => gateLeft t w.val.2.val) ho

/-- The inventory equivalence preserves BOTH primal endpoints, not just
cardinality. Hence the mask law and capacity theorems concern the same
physical potential-wire graph. -/
theorem toArrival_preserves_ends {L T : ℕ} (hT : 0 < T) (e : DepartureEdge L T) :
    edgeEnds (toArrival hT e) = departureEnds hT e := by
  cases e with
  | inl i => rfl
  | inr w =>
    by_cases hn : nextTime L w.val.1.val w.val.2.val < T
    · simp only [toArrival, hn, dite_true, edgeEnds, departureEnds]
      rw [frontier_before_next w hn]
    · simp only [toArrival, hn, dite_false, edgeEnds, departureEnds]
      rw [frontier_terminal_source hT w (Nat.le_of_not_gt hn)]

theorem wireInventory_preserves_ends {L T : ℕ} (hT : 0 < T) (e : RealEdge L T) :
    departureEnds hT (wireInventoryEquiv hT e) = edgeEnds e := by
  have h := toArrival_preserves_ends hT (toDeparture hT e)
  rw [toArrival_toDeparture hT e] at h
  exact h.symm

/-- Exactly the non-reference part of the outgoing inventory is the
spatial graph. No initial Bell bonds are silently counted in its capacity. -/
theorem spatialEdge_iff_departure {L T : ℕ} (hT : 0 < T) (e : RealEdge L T) :
    spatialEdge e ↔ ∃ w : Wire L T, wireInventoryEquiv hT e = .inr w := by
  cases e with
  | inl w =>
    by_cases hz : w.val.1.val = 0
    · simp [spatialEdge, wireInventoryEquiv, toDeparture, hz]
    · have ht : 0 < w.val.1.val := by omega
      simp [spatialEdge, ht, wireInventoryEquiv, toDeparture, hz]
  | inr i => simp [spatialEdge, wireInventoryEquiv, toDeparture]

end Research.BrickworkGeometry
