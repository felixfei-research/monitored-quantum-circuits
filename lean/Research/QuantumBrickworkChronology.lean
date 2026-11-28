import Research.QuantumWireCoefficient
import Research.BrickworkSchedule

/-!
# Actual brick-wall graph to chronological physical circuit

The schedule, local two-site basis, wire ownership and next active time are
all instantiated with the manuscript's alternating nearest-neighbour graph.
-/

namespace Research.QuantumBrickworkChronology

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.QuantumVertexRegister
open Research.QuantumCylinderNetwork Research.QuantumWireCoefficient
open Research.QuantumChronological Research.BrickworkSchedule

variable {n T q : ℕ}

def initialWire (hT : 0 < T) (i : Fin (2 * n)) : Wire (2 * n) T :=
  ⟨(⟨0, hT⟩, i), Or.inl rfl⟩

def nextWire (w : Wire (2 * n) T)
    (h : nextTime (2 * n) w.val.1.val w.val.2.val < T) : Wire (2 * n) T :=
  ⟨(⟨nextTime (2 * n) w.val.1.val w.val.2.val, h⟩, w.val.2),
    nextTime_active (2 * n) w.val.1.val w.val.2.val⟩

theorem gateOfWire_site (w : Wire (2 * n) T) :
    gateSite (gateOfWire w) (sideOfWire w) = w.val.2 := by
  rw [gateSite_eq_wire, wireOfGate_gateOfWire]

theorem gateSite_active (g : GateIndex n T) (b : Bool) :
    active (2 * n) g.val.1.val (gateSite g b).val := by
  rw [gateSite_eq_wire]
  exact (wireOfGate g b).property

theorem rank_time_le (g h : GateIndex n T)
    (hr : (schedule n T).symm g ≤ (schedule n T).symm h) : g.val.1 ≤ h.val.1 := by
  simpa only [Equiv.apply_symm_apply] using schedule_time_mono hr

/-- Along one physical site, strict chronological rank means strictly
later layer; disjoint same-layer gates cannot contribute a false step. -/
theorem rank_touch_time_lt (g h : GateIndex n T) (a b : Bool)
    (hr : (schedule n T).symm g < (schedule n T).symm h)
    (hs : gateSite g a = gateSite h b) : g.val.1 < h.val.1 := by
  have hle := rank_time_le g h hr.le
  by_contra hn
  have he : g.val.1 = h.val.1 := le_antisymm hle (not_lt.mp hn)
  have hgh := same_time_site_injective g h a b he hs
  subst h
  exact (lt_irrefl _) hr

theorem no_site_before_initial (hT : 0 < T) (i : Fin (2 * n))
    (g : GateIndex n T)
    (hr : (schedule n T).symm g < (schedule n T).symm (gateOfWire (initialWire hT i)))
    (b : Bool) : gateSite g b ≠ i := by
  intro he
  have ht := rank_touch_time_lt g (gateOfWire (initialWire hT i)) b
    (sideOfWire (initialWire hT i)) hr
    (he.trans (gateOfWire_site (initialWire hT i)).symm)
  change g.val.1.val < 0 at ht
  exact Nat.not_lt_zero _ ht

theorem no_site_between_next (g : GateIndex n T) (a : Bool)
    (hn : nextTime (2 * n) (wireOfGate g a).val.1.val (wireOfGate g a).val.2.val < T)
    (h : GateIndex n T)
    (hlo : (schedule n T).symm g < (schedule n T).symm h)
    (hhi : (schedule n T).symm h <
      (schedule n T).symm (gateOfWire (nextWire (wireOfGate g a) hn)))
    (b : Bool) : gateSite h b ≠ gateSite g a := by
  intro he
  have htlo := rank_touch_time_lt g h a b hlo he.symm
  have hsite : gateSite (gateOfWire (nextWire (wireOfGate g a) hn))
      (sideOfWire (nextWire (wireOfGate g a) hn)) = gateSite g a := by
    rw [gateOfWire_site]
    exact (gateSite_eq_wire g a).symm
  have hthi := rank_touch_time_lt h (gateOfWire (nextWire (wireOfGate g a) hn)) b
    (sideOfWire (nextWire (wireOfGate g a) hn)) hhi (he.trans hsite.symm)
  have ha := gateSite_active h b
  rw [he] at ha
  rw [gateSite_eq_wire] at ha
  have htlo' : g.val.1.val < h.val.1.val := htlo
  have hnext := nextTime_le_of_active_after htlo' ha
  change h.val.1.val < nextTime (2 * n) (wireOfGate g a).val.1.val
    (wireOfGate g a).val.2.val at hthi
  exact (not_lt_of_ge hnext) hthi

theorem no_site_after_terminal (g : GateIndex n T) (a : Bool)
    (hn : T ≤ nextTime (2 * n) g.val.1.val (gateSite g a).val)
    (h : GateIndex n T)
    (hr : (schedule n T).symm g < (schedule n T).symm h)
    (b : Bool) : gateSite h b ≠ gateSite g a := by
  intro he
  have ht := rank_touch_time_lt g h a b hr he.symm
  have ha := gateSite_active h b
  rw [he] at ha
  have hnext := nextTime_le_of_active_after ht ha
  exact (not_lt_of_ge (hn.trans hnext)) h.val.1.isLt

def defaultGate (hn : 0 < n) (hT : 0 < T) : GateIndex n T :=
  ⟨(⟨0, hT⟩, ⟨0, by omega⟩), rfl, by dsimp; omega⟩

noncomputable def gateAt (hn : 0 < n) (hT : 0 < T) (j : ℕ) : GateIndex n T :=
  if h : j < Fintype.card (GateIndex n T) then schedule n T ⟨j, h⟩
  else defaultGate hn hT

@[simp] theorem gateAt_fin (hn : 0 < n) (hT : 0 < T)
    (j : Fin (Fintype.card (GateIndex n T))) : gateAt hn hT j.val = schedule n T j := by
  simp only [gateAt, dif_pos j.isLt]

@[simp] theorem gateAt_rank (hn : 0 < n) (hT : 0 < T) (g : GateIndex n T) :
    gateAt hn hT ((schedule n T).symm g).val = g := by
  rw [gateAt_fin, Equiv.apply_symm_apply]

theorem gateAt_index (hn : 0 < n) (hT : 0 < T) (j : ℕ)
    (hj : j < Fintype.card (GateIndex n T)) :
    (schedule n T).symm (gateAt hn hT j) = ⟨j, hj⟩ := by
  simp only [gateAt, dif_pos hj, Equiv.symm_apply_apply]

noncomputable def circuitBasis (hn : 0 < n) (hT : 0 < T) (j : ℕ) :
    (Fin (2 * n) → Fin q) ≃ Pair q × (Fin (2 * n - 2) → Fin q) :=
  gateBasis (gateAt hn hT j)

theorem circuitBasis_update_site (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (j : ℕ) (b : Bool)
    (z : Fin (2 * n) → Fin q) :
    (circuitBasis hn hT j).symm ((x (gateAt hn hT j)).2, (circuitBasis hn hT j z).2)
      (gateSite (gateAt hn hT j) b) = pairPort (x (gateAt hn hT j)).2 b := by
  cases b <;> simp [circuitBasis, gateSite, pairPort]

theorem circuitBasis_update_untouched (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (j : ℕ) (i : Fin (2 * n))
    (h : ∀ b, gateSite (gateAt hn hT j) b ≠ i) (z : Fin (2 * n) → Fin q) :
    (circuitBasis hn hT j).symm ((x (gateAt hn hT j)).2, (circuitBasis hn hT j z).2) i =
      z i := by
  apply gateBasis_symm_untouched
  · exact (h false).symm
  · exact (h true).symm

noncomputable def reconstructed (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (j : ℕ) (z : Fin (2 * n) → Fin q) :
    Fin (2 * n) → Fin q :=
  reverseState (circuitBasis hn hT) (fun u => (x (gateAt hn hT u)).2)
    j (Fintype.card (GateIndex n T)) z

/-- The backwards physical input is the input port of the actual first
gate on each site, exactly the target of its reference edge. -/
theorem reconstructed_initial (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (z : Fin (2 * n) → Fin q)
    (i : Fin (2 * n)) :
    reconstructed hn hT x 0 z i = arrivalValue z x (toArrival hT (.inl i)) := by
  let w := initialWire hT i
  let g := gateOfWire w
  change reverseState (circuitBasis hn hT) (fun u => (x (gateAt hn hT u)).2)
      0 (Fintype.card (GateIndex n T)) z i = pairPort (x g).2 (sideOfWire w)
  apply reverseState_first_hit (circuitBasis hn hT) (fun u => (x (gateAt hn hT u)).2)
    0 (Fintype.card (GateIndex n T)) ((schedule n T).symm g).val i
    (pairPort (x g).2 (sideOfWire w)) (Nat.zero_le _) ((schedule n T).symm g).isLt
  · intro u _ hut y
    apply circuitBasis_update_untouched
    intro b
    apply no_site_before_initial hT i
    rw [gateAt_index hn hT u (hut.trans ((schedule n T).symm g).isLt)]
    exact hut
  · intro y
    have hh := circuitBasis_update_site hn hT x ((schedule n T).symm g).val
      (sideOfWire w) y
    rw [gateAt_rank] at hh
    have hi : gateSite g (sideOfWire w) = i := gateOfWire_site w
    rw [hi] at hh
    simpa only [gateAt_rank] using hh

/-- The reconstructed coordinate after any gate is the incoming port of
the actual next gate on that wire, or the actual terminal output. -/
theorem reconstructed_outgoing (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (z : Fin (2 * n) → Fin q)
    (g : GateIndex n T) (a : Bool) :
    reconstructed hn hT x (((schedule n T).symm g).val + 1) z (gateSite g a) =
      arrivalValue z x (toArrival hT (.inr (wireOfGate g a))) := by
  let w := wireOfGate g a
  by_cases hnext : nextTime (2 * n) w.val.1.val w.val.2.val < T
  · let v := nextWire w hnext
    let h := gateOfWire v
    have htime : g.val.1 < h.val.1 := lt_nextTime (2 * n) g.val.1.val w.val.2.val
    have hrank := rank_lt_of_time_lt g h htime
    have hvalue : arrivalValue z x (toArrival hT (.inr w)) =
        pairPort (x h).2 (sideOfWire v) := by
      simp only [toArrival, hnext, dite_true, arrivalValue]
      rfl
    rw [hvalue]
    unfold reconstructed
    apply reverseState_first_hit (circuitBasis hn hT) (fun u => (x (gateAt hn hT u)).2)
      (((schedule n T).symm g).val + 1) (Fintype.card (GateIndex n T))
      ((schedule n T).symm h).val (gateSite g a) (pairPort (x h).2 (sideOfWire v))
      (show ((schedule n T).symm g).val + 1 ≤ ((schedule n T).symm h).val from hrank)
      ((schedule n T).symm h).isLt
    · intro u hlo hhi y
      apply circuitBasis_update_untouched
      intro b
      apply no_site_between_next g a hnext
      · rw [gateAt_index hn hT u (hhi.trans ((schedule n T).symm h).isLt)]
        exact hlo
      · rw [gateAt_index hn hT u (hhi.trans ((schedule n T).symm h).isLt)]
        exact hhi
    · intro y
      have hh := circuitBasis_update_site hn hT x ((schedule n T).symm h).val
        (sideOfWire v) y
      rw [gateAt_rank] at hh
      have hi : gateSite h (sideOfWire v) = gateSite g a :=
        (gateOfWire_site v).trans (gateSite_eq_wire g a).symm
      rw [hi] at hh
      simpa only [gateAt_rank] using hh
  · have hvalue : arrivalValue z x (toArrival hT (.inr w)) = z (gateSite g a) := by
      simp only [toArrival, hnext, dite_false, arrivalValue]
      rw [gateSite_eq_wire]
    rw [hvalue]
    unfold reconstructed
    apply reverseState_preserves
    intro u hlo hhi y
    apply circuitBasis_update_untouched
    intro b
    apply no_site_after_terminal g a
    · rw [gateSite_eq_wire]
      exact Nat.le_of_not_gt hnext
    · rw [gateAt_index hn hT u hhi]
      exact hlo

noncomputable def circuitLabels (hn : 0 < n) (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q)) (j : ℕ) : Labels q :=
  outgoingLabels hT labels (gateAt hn hT j)

noncomputable def circuitGates (hn : 0 < n) (hT : 0 < T)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (j : ℕ) : Gate q :=
  (U (gateAt hn hT j)).val

theorem reconstructed_pair (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (z : Fin (2 * n) → Fin q)
    (j : Fin (Fintype.card (GateIndex n T))) :
    (circuitBasis hn hT j.val (reconstructed hn hT x (j.val + 1) z)).1 =
      (arrivalValue z x (toArrival hT (.inr (wireOfGate (schedule n T j) false))),
       arrivalValue z x (toArrival hT (.inr (wireOfGate (schedule n T j) true)))) := by
  simp only [circuitBasis, gateAt_fin, gateBasis_pair]
  apply Prod.ext
  · simpa only [Equiv.symm_apply_apply, gateSite, Bool.false_eq_true, if_false] using
      reconstructed_outgoing hn hT x z (schedule n T j) false
  · simpa only [Equiv.symm_apply_apply, gateSite, if_true] using
      reconstructed_outgoing hn hT x z (schedule n T j) true

/-- Pointwise equality of the original graph resource coefficient and the
coefficient obtained by eliminating its actual gates in chronological
order. Every wire target is discharged by the proved frontier identities. -/
theorem graphCoefficient_eq_sequentialCoefficient (hn : 0 < n) (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r z : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) :
    graphCoefficient hT labels r z x =
      sequentialCoefficient (circuitBasis hn hT) (circuitLabels hn hT labels)
        (referenceCoefficient hT labels) (Fintype.card (GateIndex n T)) r z
        (fun j => x (schedule n T j)) := by
  have hf := sequentialCoefficient_frontiers (circuitBasis hn hT)
    (circuitLabels hn hT labels) (referenceCoefficient hT labels)
    (fun j => x (gateAt hn hT j)) (Fintype.card (GateIndex n T)) r z
  simp only [gateAt_fin] at hf
  rw [hf]
  change graphCoefficient hT labels r z x =
    referenceCoefficient hT labels r (reconstructed hn hT x 0 z) *
      ∏ j : Fin (Fintype.card (GateIndex n T)),
        edgeCoeff (circuitLabels hn hT labels j.val).1 (x (schedule n T j)).1.1
          (circuitBasis hn hT j.val (reconstructed hn hT x (j.val + 1) z)).1.1 *
        edgeCoeff (circuitLabels hn hT labels j.val).2 (x (schedule n T j)).1.2
          (circuitBasis hn hT j.val (reconstructed hn hT x (j.val + 1) z)).1.2
  have hinput : reconstructed hn hT x 0 z =
      fun i => arrivalValue z x (toArrival hT (.inl i)) := by
    funext i
    exact reconstructed_initial hn hT x z i
  rw [hinput, graphCoefficient_gate_product]
  congr 1
  simp only [reconstructed_pair, circuitLabels, gateAt_fin]
  exact ((schedule n T).prod_comp _).symm

/-- The physical Choi contraction of the actual brick-wall resource is
the independently defined chronological resource amplitude, under the
constructed gate enumeration and actual two-site basis maps. -/
theorem physicalCoefficient_eq_resourceAmplitude (hn : 0 < n) (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    physicalCoefficient (graphCoefficient hT labels) U r z =
      resourceAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (circuitLabels hn hT labels) (referenceCoefficient hT labels)
        (Fintype.card (GateIndex n T)) r z := by
  classical
  rw [resourceAmplitude_eq_coefficient_sum]
  unfold physicalCoefficient
  let e : (Fin (Fintype.card (GateIndex n T)) → Pair q × Pair q) ≃
      (GateIndex n T → Pair q × Pair q) :=
    Equiv.arrowCongr (schedule n T) (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [graphCoefficient_eq_sequentialCoefficient hn hT]
  have he (j : Fin (Fintype.card (GateIndex n T))) : e x (schedule n T j) = x j := by
    simp [e]
  simp only [he]
  congr 1
  rw [← (schedule n T).prod_comp]
  apply Finset.prod_congr rfl
  intro j _
  simp only [he, circuitGates, gateAt_fin]

/-- Exact graph-to-Born amplitude normalization. This composes the actual
graph elimination with the proved one-gate Haar--Choi/Born calculation. -/
theorem physicalCoefficient_eq_physicalAmplitude (hn : 0 < n) (hT : 0 < T)
    (hq : 0 < q) (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    physicalCoefficient (graphCoefficient hT labels) U r z =
      rootDim q ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) *
        physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
          (circuitLabels hn hT labels) (referenceCoefficient hT labels)
          (Fintype.card (GateIndex n T)) r z := by
  rw [physicalCoefficient_eq_resourceAmplitude hn hT, resourceAmplitude_eq hq]

end Research.QuantumBrickworkChronology
