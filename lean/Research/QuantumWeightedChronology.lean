import Research.QuantumChronological

/-!
# Literal diagonal measurements inserted into chronological gate evolution

Arbitrary full-system diagonal factors are kept at their actual chronological
positions. Their coefficient expansion is derived before any record reduction.
-/

namespace Research.QuantumWeightedChronology

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.QuantumChronological

noncomputable def weightedResourceAmplitude {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (m : ℕ → Labels q)
    (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ) : ℕ → R → Q → ℂ
  | 0 => ψ
  | k + 1 => fun r z => d k z *
      resourceStep (e k) (U k) (m k) (weightedResourceAmplitude e U m d ψ k) r z

noncomputable def weightedPhysicalAmplitude {q : ℕ} {Q S R : Type*}
    [Fintype Q] [DecidableEq S]
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ) : ℕ → R → Q → ℂ
  | 0 => ψ
  | k + 1 => fun r z => d k z *
      (embeddedGate (e k) (U k) *ᵥ weightedPhysicalAmplitude e U d ψ k r) z

theorem weightedResourceAmplitude_unmeasured {q : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [DecidableEq S] (hq : 0 < q)
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ) (k : ℕ) :
    weightedResourceAmplitude e U (fun _ => (none, none)) d ψ k =
      weightedPhysicalAmplitude e U d ψ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r z
    simp only [weightedResourceAmplitude]
    rw [resourceStep_eq hq]
    simp only [measured, Nat.zero_add, pow_zero, one_mul, physicalStep,
      projectorCoeff, mul_one, ih, weightedPhysicalAmplitude]

noncomputable def weightedCoefficient {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (m : ℕ → Labels q)
    (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ) :
    (k : ℕ) → R → Q → (Fin k → Site q) → ℂ
  | 0, r, z, _ => ψ r z
  | k + 1, r, z, x => d k z *
      edgeCoeff (m k).1 (x (Fin.last k)).1.1 (e k z).1.1 *
      edgeCoeff (m k).2 (x (Fin.last k)).1.2 (e k z).1.2 *
      weightedCoefficient e m d ψ k r
        ((e k).symm ((x (Fin.last k)).2, (e k z).2))
        (fun i => x i.castSucc)

theorem weightedResourceAmplitude_eq_sum {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (m : ℕ → Labels q)
    (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ) (k : ℕ) (r : R) (z : Q) :
    weightedResourceAmplitude e U m d ψ k r z =
      ∑ x : Fin k → Site q, weightedCoefficient e m d ψ k r z x *
        ∏ i : Fin k, choiBra (U i.val) (x i).1 (x i).2 := by
  induction k generalizing z with
  | zero => simp [weightedResourceAmplitude, weightedCoefficient]
  | succ k ih =>
    classical
    simp only [weightedResourceAmplitude, resourceStep]
    simp_rw [ih]
    simp only [Finset.mul_sum]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Site q)).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fin.snocEquiv_apply, weightedCoefficient, Fin.snoc_last,
      Fin.snoc_castSucc, Fin.prod_univ_castSucc, Fin.coe_castSucc, Fin.val_last]
    ring

/-- Every inserted diagonal factor is evaluated at its exact backwards
reconstructed physical frontier. It is never moved past a touching gate. -/
theorem weightedCoefficient_frontiers {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (m : ℕ → Labels q)
    (d : ℕ → Q → ℂ) (ψ : R → Q → ℂ)
    (x : ℕ → Site q) (k : ℕ) (r : R) (z : Q) :
    weightedCoefficient e m d ψ k r z (fun i => x i.val) =
      sequentialCoefficient e m ψ k r z (fun i => x i.val) *
        ∏ i : Fin k, d i.val
          (reverseState e (fun i => (x i).2) (i.val + 1) k z) := by
  induction k generalizing z with
  | zero => simp [weightedCoefficient, sequentialCoefficient]
  | succ k ih =>
    rw [weightedCoefficient, sequentialCoefficient]
    simp only [Fin.val_last, Fin.coe_castSucc]
    rw [ih, Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [reverseState_ge e (fun i => (x i).2) (k + 1) (k + 1) le_rfl]
    have hf (i : Fin k) :
        reverseState e (fun i => (x i).2) (i.val + 1) (k + 1) z =
          reverseState e (fun i => (x i).2) (i.val + 1) k
            ((e k).symm ((x k).2, (e k z).2)) := by
      rw [reverseState, if_pos (by have := i.isLt; omega)]
    simp only [hf]
    ring

end Research.QuantumWeightedChronology
