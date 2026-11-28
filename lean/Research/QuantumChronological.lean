import Research.QuantumCylinderNetwork
import Mathlib.Algebra.BigOperators.Fin

/-!
# Chronological elimination of the actual Choi coefficients

The finite coefficient below is obtained by reconstructing the physical
state backwards through the local gate coordinates.  Its contraction is
proved equal to the independently defined sequential resource amplitude.
-/

namespace Research.QuantumChronological

open scoped BigOperators
open Research.HaarChoiCore Research.QuantumVertexRegister

abbrev Site (q : ℕ) := Pair q × Pair q

/-- Independent four-port coefficient of a finite chronological circuit.
The outgoing edge factors are retained, and each gate input replaces the
two active coordinates when reconstructing the preceding physical state. -/
noncomputable def sequentialCoefficient {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (m : ℕ → Labels q) (ψ : R → Q → ℂ) :
    (k : ℕ) → R → Q → (Fin k → Site q) → ℂ
  | 0, r, z, _ => ψ r z
  | k + 1, r, z, x =>
      edgeCoeff (m k).1 (x (Fin.last k)).1.1 (e k z).1.1 *
      edgeCoeff (m k).2 (x (Fin.last k)).1.2 (e k z).1.2 *
      sequentialCoefficient e m ψ k r
        ((e k).symm ((x (Fin.last k)).2, (e k z).2))
        (fun i => x i.castSucc)

/-- Finite tensor contraction equals the actual recursive resource
amplitude. This is a calculation from the gate bras and normalized edges,
with no supplied network/sequential correspondence. -/
theorem resourceAmplitude_eq_coefficient_sum {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) (k : ℕ) (r : R) (z : Q) :
    resourceAmplitude e U m ψ k r z =
      ∑ x : Fin k → Site q, sequentialCoefficient e m ψ k r z x *
        ∏ i : Fin k, choiBra (U i.val) (x i).1 (x i).2 := by
  induction k generalizing z with
  | zero => simp [resourceAmplitude, sequentialCoefficient]
  | succ k ih =>
    classical
    rw [resourceAmplitude, resourceStep]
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
    simp only [Fin.snocEquiv_apply, sequentialCoefficient, Fin.snoc_last,
      Fin.snoc_castSucc, Fin.prod_univ_castSucc, Fin.coe_castSucc, Fin.val_last]
    ring

/-- Reconstruction through the suffix beginning at `j`. Earlier gates are
not applied; all later input pairs are fixed by the tensor configuration. -/
def reverseState {q : ℕ} {Q S : Type*}
    (e : ℕ → Q ≃ Pair q × S) (b : ℕ → Pair q) (j : ℕ) : ℕ → Q → Q
  | 0, z => z
  | k + 1, z => if j ≤ k then
      reverseState e b j k ((e k).symm (b k, (e k z).2)) else z

theorem reverseState_ge {q : ℕ} {Q S : Type*}
    (e : ℕ → Q ≃ Pair q × S) (b : ℕ → Pair q)
    (j k : ℕ) (h : k ≤ j) (z : Q) : reverseState e b j k z = z := by
  cases k with
  | zero => rfl
  | succ k => simp [reverseState, show ¬ j ≤ k by omega]

/-- Gates that leave a physical site untouched leave its backwards
reconstructed coordinate unchanged over the whole suffix. -/
theorem reverseState_preserves {q : ℕ} {I A S : Type*}
    (e : ℕ → (I → A) ≃ Pair q × S) (b : ℕ → Pair q)
    (j k : ℕ) (i : I)
    (h : ∀ t, j ≤ t → t < k → ∀ z : I → A,
      ((e t).symm (b t, (e t z).2)) i = z i) (z : I → A) :
    reverseState e b j k z i = z i := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases hj : j ≤ k
    · rw [reverseState, if_pos hj]
      rw [ih (fun t ht hk => h t ht (by omega))]
      exact h k hj (by omega) z
    · simp [reverseState, hj]

/-- The first gate in a suffix touching a given physical coordinate fixes
that coordinate to its input value, independently of all later gates. -/
theorem reverseState_first_hit {q : ℕ} {I A S : Type*}
    (e : ℕ → (I → A) ≃ Pair q × S) (b : ℕ → Pair q)
    (j k t : ℕ) (i : I) (v : A) (hjt : j ≤ t) (htk : t < k)
    (hprior : ∀ u, j ≤ u → u < t → ∀ z : I → A,
      ((e u).symm (b u, (e u z).2)) i = z i)
    (hhit : ∀ z : I → A, ((e t).symm (b t, (e t z).2)) i = v)
    (z : I → A) : reverseState e b j k z i = v := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    rw [reverseState, if_pos (show j ≤ k by omega)]
    by_cases htk' : t < k
    · exact ih htk' _
    · have htk' : t = k := by omega
      subst t
      rw [reverseState_preserves e b j k i hprior]
      exact hhit z

/-- Independent edge factors after reconstructing every physical frontier.
The finite product includes exactly one outgoing pair per chronological
gate, with the separately specified initial reference coefficient. -/
theorem sequentialCoefficient_frontiers {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (m : ℕ → Labels q) (ψ : R → Q → ℂ)
    (x : ℕ → Site q) (k : ℕ) (r : R) (z : Q) :
    sequentialCoefficient e m ψ k r z (fun i => x i.val) =
      ψ r (reverseState e (fun i => (x i).2) 0 k z) *
      ∏ i : Fin k,
        edgeCoeff (m i.val).1 (x i.val).1.1
          (e i.val (reverseState e (fun i => (x i).2) (i.val + 1) k z)).1.1 *
        edgeCoeff (m i.val).2 (x i.val).1.2
          (e i.val (reverseState e (fun i => (x i).2) (i.val + 1) k z)).1.2 := by
  induction k generalizing z with
  | zero => simp [sequentialCoefficient, reverseState]
  | succ k ih =>
    rw [sequentialCoefficient]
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
    rw [reverseState, if_pos (Nat.zero_le k)]
    ring

end Research.QuantumChronological
