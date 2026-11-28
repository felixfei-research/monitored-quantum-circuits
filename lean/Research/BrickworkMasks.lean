import Research.TemporalCore
import Research.MaskPushforward
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Card

/-!
# Elementary measurement opportunities and effective brickwork wires

Time is zero based. The first matching is full. Interior sites are active
at every layer, and the two endpoints are idle precisely at odd layers.
Each elementary post-layer measurement is assigned to the preceding gate
output on that site. Final output intervals are included without adding
measurements after the horizon.
-/

namespace Research.BrickworkMasks

open scoped BigOperators

def active (L t i : ℕ) : Prop := t % 2 = 0 ∨ (0 < i ∧ i + 1 < L)

instance activeDecidable (L t i : ℕ) : Decidable (active L t i) :=
  inferInstanceAs (Decidable (t % 2 = 0 ∨ (0 < i ∧ i + 1 < L)))

abbrev Opportunity (L T : ℕ) := Fin T × Fin L
abbrev Wire (L T : ℕ) := {o : Opportunity L T // active L o.1.val o.2.val}

def ownerTime (L t i : ℕ) : ℕ := if active L t i then t else t - 1

theorem ownerTime_le (L t i : ℕ) : ownerTime L t i ≤ t := by
  unfold ownerTime
  split_ifs <;> omega

theorem ownerTime_active (L t i : ℕ) : active L (ownerTime L t i) i := by
  unfold ownerTime
  split_ifs with h
  · exact h
  · have ht : t % 2 ≠ 0 := fun ht => h (Or.inl ht)
    left
    omega

def owner {L T : ℕ} (o : Opportunity L T) : Wire L T :=
  ⟨(⟨ownerTime L o.1.val o.2.val,
      lt_of_le_of_lt (ownerTime_le L o.1.val o.2.val) o.1.isLt⟩, o.2),
    ownerTime_active L o.1.val o.2.val⟩

theorem owner_self {L T : ℕ} (e : Wire L T) : owner e.val = e := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    simp only [owner, ownerTime, e.property, if_true]
  · rfl

theorem owner_site {L T : ℕ} (o : Opportunity L T) : (owner o).val.2 = o.2 := rfl

theorem inactive_iff {L t i : ℕ} (hi : i < L) :
    ¬ active L t i ↔ t % 2 = 1 ∧ (i = 0 ∨ i + 1 = L) := by
  unfold active
  omega

theorem ownerTime_eq_iff {L t u i : ℕ} (hi : i < L) (hu : active L u i) :
    ownerTime L t i = u ↔
      t = u ∨ (t = u + 1 ∧ (i = 0 ∨ i + 1 = L) ∧ u % 2 = 0) := by
  unfold ownerTime
  split_ifs with ht
  · unfold active at ht hu
    omega
  · have ht' := (inactive_iff hi).mp ht
    unfold active at hu
    omega

/-- The actual fiber consists of the gate's own post-layer opportunity and,
only at an endpoint, the following idle-layer opportunity if it is present. -/
theorem owner_eq_iff {L T : ℕ} (o : Opportunity L T) (e : Wire L T) :
    owner o = e ↔ o.2 = e.val.2 ∧
      (o.1.val = e.val.1.val ∨
        (o.1.val = e.val.1.val + 1 ∧
          (e.val.2.val = 0 ∨ e.val.2.val + 1 = L) ∧ e.val.1.val % 2 = 0)) := by
  have h : owner o = e ↔ o.2 = e.val.2 ∧
      ownerTime L o.1.val o.2.val = e.val.1.val := by
    constructor
    · intro he
      have hv := congrArg Subtype.val he
      constructor
      · simpa only [owner] using congrArg Prod.snd hv
      · simpa only [owner] using congrArg (fun p => p.1.val) hv
    · rintro ⟨hs, ht⟩
      apply Subtype.ext
      exact Prod.ext (Fin.ext ht) hs
  rw [h]
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    rw [hs] at ht
    exact (ownerTime_eq_iff e.val.2.isLt e.property).mp ht
  · rintro ⟨hs, ht⟩
    refine ⟨hs, ?_⟩
    rw [hs]
    exact (ownerTime_eq_iff e.val.2.isLt e.property).mpr ht

abbrev OwnerFiber {L T : ℕ} (e : Wire L T) :=
  {o : Opportunity L T // owner o = e}

def intervalLength {L T : ℕ} (e : Wire L T) : ℕ := Fintype.card (OwnerFiber e)

theorem intervalLength_pos {L T : ℕ} (e : Wire L T) : 0 < intervalLength e := by
  exact Fintype.card_pos_iff.mpr ⟨⟨e.val, owner_self e⟩⟩

def fiberOffset {L T : ℕ} (e : Wire L T) (o : OwnerFiber e) : Fin 2 :=
  ⟨o.val.1.val - e.val.1.val, by
    have h := ((owner_eq_iff o.val e).mp o.property).2
    rcases h with h | ⟨h, _, _⟩ <;> omega⟩

theorem fiberOffset_injective {L T : ℕ} (e : Wire L T) :
    Function.Injective (fiberOffset e) := by
  intro a b hab
  have ha := (owner_eq_iff a.val e).mp a.property
  have hb := (owner_eq_iff b.val e).mp b.property
  have hdiff := congrArg Fin.val hab
  change a.val.1.val - e.val.1.val = b.val.1.val - e.val.1.val at hdiff
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    rcases ha.2 with ha' | ⟨ha', _, _⟩ <;>
      rcases hb.2 with hb' | ⟨hb', _, _⟩ <;> omega
  · exact ha.1.trans hb.1.symm

/-- The bound is for every actual wire at every finite horizon, including
the terminal interval. It is derived from the ownership function. -/
theorem intervalLength_le_two {L T : ℕ} (e : Wire L T) : intervalLength e ≤ 2 := by
  simpa [intervalLength] using Fintype.card_le_of_injective (fiberOffset e)
    (fiberOffset_injective e)

theorem intervalLength_one_or_two {L T : ℕ} (e : Wire L T) :
    intervalLength e = 1 ∨ intervalLength e = 2 := by
  have hp := intervalLength_pos e
  have hle := intervalLength_le_two e
  omega

noncomputable def effectiveMask {L T : ℕ} (σ : Opportunity L T → Bool) : Wire L T → Bool :=
  MaskPushforward.effective owner σ

def edgeProbability {L T : ℕ} (p : ℝ) (e : Wire L T) : ℝ :=
  1 - (1 - p) ^ intervalLength e

theorem edgeProbability_eq_fiber {L T : ℕ} (p : ℝ) (e : Wire L T) :
    edgeProbability p e = MaskPushforward.effectiveParameter owner (fun _ : Opportunity L T => p) e := by
  simp [edgeProbability, MaskPushforward.effectiveParameter, intervalLength,
    MaskPushforward.Fiber, OwnerFiber]

theorem edgeProbability_nonneg {L T : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : Wire L T) : 0 ≤ edgeProbability p e := by
  rcases intervalLength_one_or_two e with h | h
  · simp [edgeProbability, h, hp0]
  · simp only [edgeProbability, h]
    nlinarith

theorem edgeProbability_le_one {L T : ℕ} (p : ℝ) (hp1 : p ≤ 1) (e : Wire L T) :
    edgeProbability p e ≤ 1 :=
  sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem edgeProbability_le_two_mul {L T : ℕ} (p : ℝ) (hp0 : 0 ≤ p)
    (e : Wire L T) : edgeProbability p e ≤ 2 * p := by
  rcases intervalLength_one_or_two e with h | h
  · simp only [edgeProbability, h, pow_one]
    linarith
  · simp only [edgeProbability, h]
    nlinarith [sq_nonneg p]

/-- Exact all-size pushforward of the elementary independent post-layer
measurement mask to the actual outgoing-wire intervals, including the
final output intervals. This proves the whole product law, not just its
one-edge marginals. -/
theorem raw_to_effective_mask_mass {L T : ℕ} (p : ℝ) (η : Wire L T → Bool) :
    (∑ σ : Opportunity L T → Bool,
      if effectiveMask σ = η then TemporalCore.maskMass (fun _ => p) σ else 0) =
      TemporalCore.maskMass (edgeProbability p) η := by
  have he : MaskPushforward.effectiveParameter owner (fun _ : Opportunity L T => p) =
      edgeProbability p := funext (fun e => (edgeProbability_eq_fiber p e).symm)
  simpa only [effectiveMask, he] using
    MaskPushforward.effective_mask_mass owner (fun _ : Opportunity L T => p) η

theorem raw_to_effective_expectation {L T : ℕ} (p : ℝ) (F : (Wire L T → Bool) → ℝ) :
    (∑ σ : Opportunity L T → Bool, TemporalCore.maskMass (fun _ => p) σ *
      F (effectiveMask σ)) =
      ∑ η : Wire L T → Bool, TemporalCore.maskMass (edgeProbability p) η * F η := by
  have he : MaskPushforward.effectiveParameter owner (fun _ : Opportunity L T => p) =
      edgeProbability p := funext (fun e => (edgeProbability_eq_fiber p e).symm)
  simpa only [effectiveMask, he] using
    MaskPushforward.effective_expectation owner (fun _ : Opportunity L T => p) F

theorem effective_mask_probability {L T : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ η : Wire L T → Bool, 0 ≤ TemporalCore.maskMass (edgeProbability p) η) ∧
    (∑ η : Wire L T → Bool, TemporalCore.maskMass (edgeProbability p) η) = 1 := by
  exact ⟨TemporalCore.maskMass_nonneg _ (edgeProbability_nonneg p hp0 hp1)
    (edgeProbability_le_one p hp1), TemporalCore.maskMass_sum_one _⟩

end Research.BrickworkMasks
