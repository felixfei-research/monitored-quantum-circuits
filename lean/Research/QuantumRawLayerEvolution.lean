import Research.QuantumWeightedChronology
import Research.QuantumBrickworkChronology
import Research.BrickworkPrefixSchedule
import Research.BrickworkRecords

/-!
# Literal after-layer measurements in the original physical evolution

Each layer applies exactly its consecutive interval of actual matching
gates and then all selected site projectors, including idle endpoints.
The same evolution is the chronological weighted recurrence with these
projectors inserted only after the final gate of their physical layer.
-/

namespace Research.QuantumRawLayerEvolution

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumBrickworkChronology
open Research.BrickworkPrefixSchedule Research.QuantumWeightedChronology

variable {L n T q : ℕ}

noncomputable def rawOpportunityLabels (σ : Opportunity L T → Bool)
    (r : RawRecord q σ) (o : Opportunity L T) : Option (Fin q) :=
  if h : σ o = true then some (r ⟨o, h⟩) else none

noncomputable def rawLayerFactor (σ : Opportunity L T → Bool)
    (r : RawRecord q σ) (t : Fin T) (z : Fin L → Fin q) : ℂ :=
  ∏ i : Fin L, projectorCoeff (rawOpportunityLabels σ r (t, i)) (z i)

noncomputable def rawGateWeight (n T : ℕ) (σ : Opportunity (2 * n) T → Bool)
    (r : RawRecord q σ) (j : ℕ) (z : Fin (2 * n) → Fin q) : ℂ :=
  ∏ t : Fin T, if gateCountBefore n T (t.val + 1) = j + 1 then rawLayerFactor σ r t z else 1

noncomputable def unitaryBlock {Q S R : Type*} [Fintype Q] [DecidableEq S]
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (start : ℕ) (ψ : R → Q → ℂ) :
    ℕ → R → Q → ℂ
  | 0 => ψ
  | k + 1 => fun r z => (embeddedGate (e (start + k)) (U (start + k)) *ᵥ
      unitaryBlock e U start ψ k r) z

noncomputable def literalLayerAmplitude {R : Type*} (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) : ℕ → R → (Fin (2 * n) → Fin q) → ℂ
  | 0 => ψ
  | t + 1 => fun a z => (if ht : t < T then rawLayerFactor σ r ⟨t, ht⟩ z else 1) *
      unitaryBlock (circuitBasis hn hT) (circuitGates hn hT U)
        (gateCountBefore n T t) (literalLayerAmplitude hn hT σ r U ψ t)
        (gateCountBefore n T (t + 1) - gateCountBefore n T t) a z

/-- Distinct physical layers have distinct final gate ranks. -/
theorem layerEnd_strictMono (hn : 2 ≤ n) :
    StrictMono (fun t : Fin T => gateCountBefore n T (t.val + 1)) := by
  intro t u htu
  exact lt_of_le_of_lt (gateCountBefore_mono (show t.val + 1 ≤ u.val from htu))
    (gateCountBefore_step_strict hn u.val u.isLt)

/-- There is no after-layer measurement inside an unfinished matching layer. -/
theorem rawGateWeight_inside (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (t : Fin T) (j : ℕ) (z : Fin (2 * n) → Fin q)
    (hlo : gateCountBefore n T t.val ≤ j)
    (hhi : j + 1 < gateCountBefore n T (t.val + 1)) :
    rawGateWeight n T σ r j z = 1 := by
  unfold rawGateWeight
  apply Finset.prod_eq_one
  intro u _
  apply if_neg
  intro he
  rcases Nat.lt_or_ge u.val t.val with hut | htu
  · have hle : gateCountBefore n T (u.val + 1) ≤ gateCountBefore n T t.val :=
      gateCountBefore_mono (by omega)
    omega
  · have hle := gateCountBefore_mono (n := n) (T := T) (Nat.add_le_add_right htu 1)
    omega

/-- The last gate carries exactly that layer's complete original projector,
with idle endpoint measurements included in the same full-site product. -/
theorem rawGateWeight_last (hn : 2 ≤ n) (σ : Opportunity (2 * n) T → Bool)
    (r : RawRecord q σ) (t : Fin T) (z : Fin (2 * n) → Fin q) :
    rawGateWeight n T σ r (gateCountBefore n T (t.val + 1) - 1) z =
      rawLayerFactor σ r t z := by
  have hp := gateCountBefore_pos hn t.val t.isLt
  unfold rawGateWeight
  rw [Finset.prod_eq_single t]
  · rw [if_pos (by omega)]
  · intro u _ hut
    apply if_neg
    intro he
    have heq : gateCountBefore n T (u.val + 1) = gateCountBefore n T (t.val + 1) := by omega
    exact hut ((layerEnd_strictMono hn).injective heq)
  · simp

section BlockIdentity

variable {Q S R : Type*} [Fintype Q] [DecidableEq S]
variable (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
variable (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ)

theorem weightedPhysicalAmplitude_unitaryBlock (start k : ℕ)
    (hd : ∀ j, start ≤ j → j < start + k → ∀ z, d j z = 1) :
    weightedPhysicalAmplitude e U d ψ (start + k) =
      unitaryBlock e U start (weightedPhysicalAmplitude e U d ψ start) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := ih (fun j hlo hhi => hd j hlo (by omega))
    funext r z
    change d (start + k) z *
      (embeddedGate (e (start + k)) (U (start + k)) *ᵥ
        weightedPhysicalAmplitude e U d ψ (start + k) r) z = _
    rw [hd (start + k) (by omega) (by omega) z, one_mul, hp]
    rfl

theorem weightedPhysicalAmplitude_block_final (start k : ℕ)
    (hd : ∀ j, start ≤ j → j < start + k → ∀ z, d j z = 1) (r : R) (z : Q) :
    weightedPhysicalAmplitude e U d ψ (start + k + 1) r z =
      d (start + k) z *
        unitaryBlock e U start (weightedPhysicalAmplitude e U d ψ start) (k + 1) r z := by
  rw [weightedPhysicalAmplitude,
    weightedPhysicalAmplitude_unitaryBlock e U d ψ start k hd]
  rfl

end BlockIdentity

/-- At each physical layer boundary, the original after-layer evolution is
exactly the weighted chronological evolution, with no measurement moved
through a gate acting on its site. -/
theorem literalLayerAmplitude_eq_weighted_prefix {R : Type*} (hn : 2 ≤ n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) (t : ℕ) (ht : t ≤ T) :
    literalLayerAmplitude (by omega : 0 < n) hT σ r U ψ t =
      weightedPhysicalAmplitude (circuitBasis (by omega : 0 < n) hT) (circuitGates (by omega : 0 < n) hT U)
        (rawGateWeight n T σ r) ψ (gateCountBefore n T t) := by
  induction t with
  | zero => simp only [literalLayerAmplitude, gateCountBefore_zero, weightedPhysicalAmplitude]
  | succ t ih =>
    have htT : t < T := by omega
    have hc := gateCountBefore_step_strict hn t htT
    let a := gateCountBefore n T t
    let b := gateCountBefore n T (t + 1)
    let k := b - a - 1
    have hak : a + k + 1 = b := by dsimp [a, b, k]; omega
    have hak' : a + k = b - 1 := by omega
    have hk : k + 1 = b - a := by omega
    have hd (j : ℕ) (hlo : a ≤ j) (hhi : j < a + k) (z) :
        rawGateWeight n T σ r j z = 1 :=
      rawGateWeight_inside σ r (⟨t, htT⟩ : Fin T) j z hlo (by change j + 1 < b; omega)
    have hblock := weightedPhysicalAmplitude_block_final
      (circuitBasis (by omega : 0 < n) hT) (circuitGates (by omega : 0 < n) hT U)
      (rawGateWeight n T σ r) ψ a k hd
    funext v z
    simp only [literalLayerAmplitude, dif_pos htT]
    rw [ih (by omega)]
    have hb := hblock v z
    rw [hak, hak', hk, rawGateWeight_last hn σ r (⟨t, htT⟩ : Fin T) z] at hb
    exact hb.symm

/-- Endpoint equality with the actual full chronological gate count. -/
theorem literalLayerAmplitude_eq_weighted {R : Type*} (hn : 2 ≤ n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) :
    literalLayerAmplitude (by omega : 0 < n) hT σ r U ψ T =
      weightedPhysicalAmplitude (circuitBasis (by omega : 0 < n) hT)
        (circuitGates (by omega : 0 < n) hT U) (rawGateWeight n T σ r) ψ
        (Fintype.card (GateIndex n T)) := by
  simpa only [gateCountBefore_horizon] using
    literalLayerAmplitude_eq_weighted_prefix hn hT σ r U ψ T le_rfl

end Research.QuantumRawLayerEvolution
