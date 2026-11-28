import Research.BrickworkSchedule

/-!
# Physical layer prefixes in the actual chronological gate enumeration

Every physical layer is an exact consecutive rank interval. Counts are
constructed from the original valid-gate subtype, without a closed-form
count assumption or an assumed prefix partition.
-/

namespace Research.BrickworkPrefixSchedule

open Research.QuantumVertexRegister Research.BrickworkSchedule

variable {n T : ℕ}

abbrev GatesBefore (n T t : ℕ) := {g : GateIndex n T // g.val.1.val < t}

def gateCountBefore (n T t : ℕ) : ℕ := Fintype.card (GatesBefore n T t)

/-- Physical times below t are exactly the first gateCountBefore(t) ranks. -/
theorem rank_lt_gateCountBefore_iff (g : GateIndex n T) (t : ℕ) :
    ((schedule n T).symm g).val < gateCountBefore n T t ↔ g.val.1.val < t := by
  constructor
  · intro hk
    by_contra ht
    let f : GatesBefore n T t → Fin ((schedule n T).symm g).val := fun h =>
      ⟨((schedule n T).symm h.val).val,
        rank_lt_of_time_lt h.val g (show h.val.val.1 < g.val.1 by
          change h.val.val.1.val < g.val.1.val
          exact lt_of_lt_of_le h.property (Nat.le_of_not_gt ht))⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply (schedule n T).symm.injective
      apply Fin.ext
      exact congrArg (fun i : Fin ((schedule n T).symm g).val => i.val) hab
    have hc := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hc
    exact (not_lt_of_ge hc) hk
  · intro ht
    let k := (schedule n T).symm g
    let f : Fin (k.val + 1) → GatesBefore n T t := fun j =>
      ⟨schedule n T ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) k.isLt⟩, by
        have hj : (⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) k.isLt⟩ :
            Fin (Fintype.card (GateIndex n T))) ≤ k := Nat.le_of_lt_succ j.isLt
        have hm := schedule_time_mono hj
        change (schedule n T ⟨j.val, _⟩).val.1 ≤ (schedule n T k).val.1 at hm
        rw [show schedule n T k = g from (schedule n T).apply_symm_apply g] at hm
        exact lt_of_le_of_lt hm ht⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have habv := congrArg (fun v : GatesBefore n T t => v.val) hab
      have he := (schedule n T).injective habv
      exact congrArg (fun i : Fin (Fintype.card (GateIndex n T)) => i.val) he
    have hc := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hc
    exact hc

theorem schedule_before_iff (j : Fin (Fintype.card (GateIndex n T))) (t : ℕ) :
    j.val < gateCountBefore n T t ↔ (schedule n T j).val.1.val < t := by
  simpa only [Equiv.symm_apply_apply] using rank_lt_gateCountBefore_iff (schedule n T j) t

theorem gateCountBefore_le_card (t : ℕ) :
    gateCountBefore n T t ≤ Fintype.card (GateIndex n T) :=
  Fintype.card_subtype_le _

theorem gateCountBefore_mono : Monotone (gateCountBefore n T) := by
  intro t u htu
  exact Fintype.card_subtype_mono _ _ (fun g hg => lt_of_lt_of_le hg htu)

@[simp] theorem gateCountBefore_zero : gateCountBefore n T 0 = 0 := by
  letI : IsEmpty (GatesBefore n T 0) := ⟨fun g => Nat.not_lt_zero _ g.property⟩
  exact Fintype.card_eq_zero

@[simp] theorem gateCountBefore_horizon :
    gateCountBefore n T T = Fintype.card (GateIndex n T) := by
  exact Fintype.card_congr {
    toFun := Subtype.val
    invFun := fun g => ⟨g, g.val.1.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Exact half-open rank interval of one physical matching layer. -/
theorem rank_mem_layer_iff (g : GateIndex n T) (t : ℕ) :
    (gateCountBefore n T t ≤ ((schedule n T).symm g).val ∧
      ((schedule n T).symm g).val < gateCountBefore n T (t + 1)) ↔ g.val.1.val = t := by
  rw [← not_lt, rank_lt_gateCountBefore_iff, rank_lt_gateCountBefore_iff]
  omega

/-- Every original physical layer contains a valid gate when n≥2, including
an odd layer whose leftmost valid pair starts at site 1. -/
def firstGateInLayer (hn : 2 ≤ n) (t : Fin T) : GateIndex n T :=
  ⟨(t, ⟨t.val % 2, by have hp := Nat.mod_lt t.val (by omega : 0 < 2); omega⟩), by
    constructor
    · exact Nat.mod_eq_of_lt (Nat.mod_lt t.val (by omega : 0 < 2))
    · change t.val % 2 + 1 < 2 * n
      have hp := Nat.mod_lt t.val (by omega : 0 < 2)
      omega⟩

theorem gateCountBefore_step_strict (hn : 2 ≤ n) (t : ℕ) (ht : t < T) :
    gateCountBefore n T t < gateCountBefore n T (t + 1) := by
  let g := firstGateInLayer hn (⟨t, ht⟩ : Fin T)
  have hi := (rank_mem_layer_iff g t).mpr rfl
  exact lt_of_le_of_lt hi.1 hi.2

theorem gateCountBefore_pos (hn : 2 ≤ n) (t : ℕ) (ht : t < T) :
    0 < gateCountBefore n T (t + 1) :=
  lt_of_le_of_lt (Nat.zero_le _) (gateCountBefore_step_strict hn t ht)

/-- Restricting the proved chronological bijection gives the actual layer
bijection, so finite gate products and sums can be reindexed without a
separately supplied layer-partition identity. -/
noncomputable def layerRankEquiv (n T t : ℕ) :
    {j : Fin (Fintype.card (GateIndex n T)) //
      gateCountBefore n T t ≤ j.val ∧ j.val < gateCountBefore n T (t + 1)} ≃
      {g : GateIndex n T // g.val.1.val = t} where
  toFun j := ⟨schedule n T j.val, (rank_mem_layer_iff _ t).mp (by simpa using j.property)⟩
  invFun g := ⟨(schedule n T).symm g.val, (rank_mem_layer_iff _ t).mpr g.property⟩
  left_inv j := by apply Subtype.ext; exact (schedule n T).symm_apply_apply j.val
  right_inv g := by apply Subtype.ext; exact (schedule n T).apply_symm_apply g.val

end Research.BrickworkPrefixSchedule
