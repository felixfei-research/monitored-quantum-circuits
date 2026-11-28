import Research.BrickworkMasks

/-!
# Exact incoming/outgoing inventory of brickwork wire intervals

An active gate input is indexed by its arrival time. A physical effective
edge is indexed by its previous departure time. The first arrivals are
reference bonds and the terminal intervals end at the output boundary.
The equivalence below identifies both finite inventories at every horizon.
-/

namespace Research.BrickworkWireEquiv

open Research.BrickworkMasks

def nextTime (L t i : ℕ) : ℕ :=
  if active L (t + 1) i then t + 1 else t + 2

theorem lt_nextTime (L t i : ℕ) : t < nextTime L t i := by
  unfold nextTime
  split_ifs <;> omega

theorem nextTime_le (L t i : ℕ) : nextTime L t i ≤ t + 2 := by
  unfold nextTime
  split_ifs <;> omega

theorem nextTime_active (L t i : ℕ) : active L (nextTime L t i) i := by
  unfold nextTime
  split_ifs with h
  · exact h
  · unfold active at *
    omega

theorem owner_before_next {L t i : ℕ} (ha : active L t i) :
    ownerTime L (nextTime L t i - 1) i = t := by
  unfold nextTime
  split_ifs with h
  · simp [ownerTime, ha]
  · simp [ownerTime, h]

theorem next_after_owner {L t i : ℕ} (ht : 0 < t) (ha : active L t i) :
    nextTime L (ownerTime L (t - 1) i) i = t := by
  unfold ownerTime nextTime active at *
  split_ifs <;> omega

theorem next_owner_at_horizon {L T i : ℕ} (hT : 0 < T) :
    T ≤ nextTime L (ownerTime L (T - 1) i) i := by
  unfold ownerTime nextTime active
  split_ifs <;> omega

theorem owner_terminal {L T t i : ℕ} (ht : t < T) (ha : active L t i)
    (hn : T ≤ nextTime L t i) : ownerTime L (T - 1) i = t := by
  unfold nextTime at hn
  unfold ownerTime active at *
  split_ifs at * <;> omega

abbrev ArrivalEdge (L T : ℕ) := Wire L T ⊕ Fin L
abbrev DepartureEdge (L T : ℕ) := Fin L ⊕ Wire L T

def toDeparture {L T : ℕ} (hT : 0 < T) : ArrivalEdge L T → DepartureEdge L T
  | .inl w =>
      if hz : w.val.1.val = 0 then .inl w.val.2
      else .inr (owner (⟨w.val.1.val - 1, by have := w.val.1.isLt; omega⟩, w.val.2))
  | .inr i => .inr (owner (⟨T - 1, by omega⟩, i))

def toArrival {L T : ℕ} (hT : 0 < T) : DepartureEdge L T → ArrivalEdge L T
  | .inl i => .inl ⟨(⟨0, hT⟩, i), Or.inl rfl⟩
  | .inr w =>
      if hn : nextTime L w.val.1.val w.val.2.val < T then
        .inl ⟨(⟨nextTime L w.val.1.val w.val.2.val, hn⟩, w.val.2),
          nextTime_active L w.val.1.val w.val.2.val⟩
      else .inr w.val.2

theorem toDeparture_toArrival {L T : ℕ} (hT : 0 < T) (e : DepartureEdge L T) :
    toDeparture hT (toArrival hT e) = e := by
  cases e with
  | inl i => simp [toArrival, toDeparture]
  | inr w =>
    by_cases hn : nextTime L w.val.1.val w.val.2.val < T
    · have hz : nextTime L w.val.1.val w.val.2.val ≠ 0 := by
        have := lt_nextTime L w.val.1.val w.val.2.val
        omega
      simp only [toArrival, hn, dite_true, toDeparture, hz, dite_false]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact owner_before_next w.property
      · rfl
    · simp only [toArrival, hn, dite_false, toDeparture]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact owner_terminal w.val.1.isLt w.property (Nat.le_of_not_gt hn)
      · rfl

theorem toArrival_toDeparture {L T : ℕ} (hT : 0 < T) (e : ArrivalEdge L T) :
    toArrival hT (toDeparture hT e) = e := by
  cases e with
  | inl w =>
    by_cases hz : w.val.1.val = 0
    · simp only [toDeparture, hz, dite_true, toArrival]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext hz.symm
      · rfl
    · have ht : 0 < w.val.1.val := by omega
      have he := next_after_owner ht w.property
      have hn : nextTime L (ownerTime L (w.val.1.val - 1) w.val.2.val) w.val.2.val < T := by
        rw [he]
        exact w.val.1.isLt
      simp only [toDeparture, hz, dite_false, toArrival, owner, hn, dite_true]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext he
      · rfl
  | inr i =>
    have hn : ¬ nextTime L (ownerTime L (T - 1) i.val) i.val < T :=
      Nat.not_lt.mpr (next_owner_at_horizon hT)
    simp only [toDeparture, toArrival, owner, hn, dite_false]

/-- Arrival-indexed real bonds equal reference bonds plus the exact
departure-indexed effective wires used by the original-mask pushforward. -/
def wireInventoryEquiv {L T : ℕ} (hT : 0 < T) :
    ArrivalEdge L T ≃ DepartureEdge L T where
  toFun := toDeparture hT
  invFun := toArrival hT
  left_inv := toArrival_toDeparture hT
  right_inv := toDeparture_toArrival hT

end Research.BrickworkWireEquiv
