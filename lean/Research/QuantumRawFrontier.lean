import Research.QuantumGraphRecords
import Research.QuantumWeightedChronology
import Research.BrickworkPrefixSchedule

/-!
# The true after-layer frontier of every original measurement opportunity

The full-system state after a physical layer is reconstructed from the
later gate inputs. Its site coordinate is proved to be the target value of
the exact graphOwner wire, including idle endpoint opportunities.
-/

namespace Research.QuantumRawFrontier

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.BrickworkGraphMask Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumGraphResource
open Research.QuantumCylinderNetwork Research.QuantumBrickworkChronology
open Research.QuantumWireCoefficient Research.BrickworkSchedule
open Research.QuantumChronological Research.BrickworkPrefixSchedule

variable {n T q : ℕ}

theorem owner_next_after_opportunity (o : Opportunity (2 * n) T) :
    o.1.val < nextTime (2 * n) (owner o).val.1.val (owner o).val.2.val := by
  have h := next_owner_at_horizon (L := 2 * n) (T := o.1.val + 1) (i := o.2.val)
    (by omega : 0 < o.1.val + 1)
  simpa only [Nat.add_sub_cancel, owner] using h

theorem gateAt_time_of_after_prefix (hn : 0 < n) (hT : 0 < T)
    (t u : ℕ) (hu : u < Fintype.card (GateIndex n T))
    (hp : gateCountBefore n T t ≤ u) : t ≤ (gateAt hn hT u).val.1.val := by
  by_contra h
  have hr := (rank_lt_gateCountBefore_iff (gateAt hn hT u) t).mpr (Nat.lt_of_not_ge h)
  rw [gateAt_index hn hT u hu] at hr
  exact (not_lt_of_ge hp) hr

/-- Exact original measurement frontier, without moving a measurement
across a gate acting on its site. Idle-layer endpoint measurements are
identified with their same proved physical interval. -/
theorem reconstructed_opportunity (hn : 0 < n) (hT : 0 < T)
    (x : GateIndex n T → Pair q × Pair q) (z : Fin (2 * n) → Fin q)
    (o : Opportunity (2 * n) T) :
    reconstructed hn hT x (gateCountBefore n T (o.1.val + 1)) z o.2 =
      arrivalValue z x (graphOwner hT o) := by
  let w := owner o
  have hafter : o.1.val < nextTime (2 * n) w.val.1.val w.val.2.val :=
    owner_next_after_opportunity o
  have howner : w.val.1.val ≤ o.1.val := ownerTime_le (2 * n) o.1.val o.2.val
  change reconstructed hn hT x (gateCountBefore n T (o.1.val + 1)) z o.2 =
    arrivalValue z x (toArrival hT (.inr w))
  by_cases hnext : nextTime (2 * n) w.val.1.val w.val.2.val < T
  · let v := nextWire w hnext
    let g := gateOfWire v
    have hvalue : arrivalValue z x (toArrival hT (.inr w)) =
        pairPort (x g).2 (sideOfWire v) := by
      simp only [toArrival, hnext, dite_true, arrivalValue]
      rfl
    rw [hvalue]
    have hp : gateCountBefore n T (o.1.val + 1) ≤ ((schedule n T).symm g).val := by
      by_contra hh
      have ht := (rank_lt_gateCountBefore_iff g (o.1.val + 1)).mp (Nat.lt_of_not_ge hh)
      change nextTime (2 * n) w.val.1.val w.val.2.val < o.1.val + 1 at ht
      omega
    unfold reconstructed
    apply reverseState_first_hit (circuitBasis hn hT) (fun u => (x (gateAt hn hT u)).2)
      (gateCountBefore n T (o.1.val + 1)) (Fintype.card (GateIndex n T))
      ((schedule n T).symm g).val o.2 (pairPort (x g).2 (sideOfWire v)) hp
      ((schedule n T).symm g).isLt
    · intro u hlo hhi y
      apply circuitBasis_update_untouched
      intro b he
      have hu := hhi.trans ((schedule n T).symm g).isLt
      have htime := gateAt_time_of_after_prefix hn hT (o.1.val + 1) u hu hlo
      have hactive := gateSite_active (gateAt hn hT u) b
      rw [he] at hactive
      have ht : w.val.1.val < (gateAt hn hT u).val.1.val := by omega
      have hfirst := nextTime_le_of_active_after ht hactive
      have hsite : gateSite g (sideOfWire v) = o.2 := gateOfWire_site v
      have hr : (schedule n T).symm (gateAt hn hT u) < (schedule n T).symm g := by
        rw [gateAt_index hn hT u hu]
        exact hhi
      have hbefore := rank_touch_time_lt (gateAt hn hT u) g b (sideOfWire v) hr
        (he.trans hsite.symm)
      exact (not_lt_of_ge hfirst) hbefore
    · intro y
      have hh := circuitBasis_update_site hn hT x ((schedule n T).symm g).val (sideOfWire v) y
      rw [gateAt_rank] at hh
      have hsite : gateSite g (sideOfWire v) = o.2 := gateOfWire_site v
      rw [hsite] at hh
      simpa only [gateAt_rank] using hh
  · have hvalue : arrivalValue z x (toArrival hT (.inr w)) = z o.2 := by
      simp only [toArrival, hnext, dite_false, arrivalValue]
      rfl
    rw [hvalue]
    unfold reconstructed
    apply reverseState_preserves
    intro u hlo hhi y
    apply circuitBasis_update_untouched
    intro b he
    have htime := gateAt_time_of_after_prefix hn hT (o.1.val + 1) u hhi hlo
    have hactive := gateSite_active (gateAt hn hT u) b
    rw [he] at hactive
    have ht : w.val.1.val < (gateAt hn hT u).val.1.val := by omega
    have hfirst := nextTime_le_of_active_after ht hactive
    have hterminal := Nat.le_of_not_gt hnext
    exact (not_lt_of_ge (hterminal.trans hfirst)) (gateAt hn hT u).val.1.isLt

end Research.QuantumRawFrontier
