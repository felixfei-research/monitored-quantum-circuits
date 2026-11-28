import Research.QuantumTensorization

/-!
# Exact Hilbert--Schmidt centering for reference compression

The map is the actual trace-removal operation on a finite matrix, including
arbitrary quantum spectators. The orthogonal-projection estimate is derived
entry by entry; it is not supplied as a norm hypothesis.
-/

namespace Research.QuantumHSCompression

open scoped BigOperators Matrix
open Research.QuantumCutCore Research.QuantumTensorization

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def tracelessPart (X : Mat n) : Mat n :=
  X - Matrix.diagonal (fun _ => (Complex.ofReal ((Fintype.card n : ℝ)⁻¹) * Matrix.trace X))

theorem hsSq_sub_diagonal (X : Mat n) (z : ℂ) :
    hsSq (X - Matrix.diagonal (fun _ => z)) =
      hsSq X + (Fintype.card n : ℝ) * Complex.normSq z -
        2 * (Matrix.trace X * (starRingEnd ℂ) z).re := by
  have hd : (∑ i : n, ∑ j : n,
      Complex.normSq (Matrix.diagonal (fun _ : n => z) i j)) =
      (Fintype.card n : ℝ) * Complex.normSq z := by
    change hsSq (Matrix.diagonal (fun _ : n => z)) = _
    rw [hsSq_diagonal]
    simp
  have hc : (∑ i : n, ∑ j : n,
      2 * (X i j * (starRingEnd ℂ) (Matrix.diagonal (fun _ : n => z) i j)).re) =
      2 * (Matrix.trace X * (starRingEnd ℂ) z).re := by
    simp [Matrix.diagonal_apply, apply_ite, Matrix.trace,
      Finset.mul_sum, Finset.sum_mul]
  unfold hsSq Research.BornConservation.bornWeight
  simp only [Matrix.sub_apply, Complex.normSq_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hd, hc]

/-- The exact Pythagorean identity behind centering. The input may be any
complex matrix, including a nonpositive intermediate interface term. -/
theorem tracelessPart_hsSq (X : Mat n) :
    hsSq (tracelessPart X) = hsSq X -
      (Fintype.card n : ℝ)⁻¹ * Complex.normSq (Matrix.trace X) := by
  classical
  by_cases hn : Fintype.card n = 0
  · haveI : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
    simp [tracelessPart, hsSq, Research.BornConservation.bornWeight]
  have hd : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [tracelessPart, hsSq_sub_diagonal]
  have hcross : (Matrix.trace X *
      (starRingEnd ℂ) (Complex.ofReal ((Fintype.card n : ℝ)⁻¹) * Matrix.trace X)).re =
      (Fintype.card n : ℝ)⁻¹ * Complex.normSq (Matrix.trace X) := by
    rw [map_mul, Complex.conj_ofReal]
    rw [mul_left_comm, Complex.mul_conj]
    simp
  rw [hcross, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp
  ring

theorem tracelessPart_hsSq_le (X : Mat n) :
    hsSq (tracelessPart X) ≤ hsSq X := by
  rw [tracelessPart_hsSq]
  exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Complex.normSq_nonneg _))

noncomputable def centerReference {B : Type*} (X : Mat (n × B)) : Mat (n × B) :=
  fun x y => tracelessPart (matrixBlock X x.2 y.2) x.1 y.1

theorem centerReference_block {B : Type*} (X : Mat (n × B)) (i j : B) :
    matrixBlock (centerReference X) i j = tracelessPart (matrixBlock X i j) := rfl

/-- Complete Hilbert--Schmidt contraction: arbitrary matrix spectators cost
no dimension factor. -/
theorem centerReference_hsSq_le {B : Type*} [Fintype B] (X : Mat (n × B)) :
    hsSq (centerReference X) ≤ hsSq X := by
  rw [hsSq_sum_blocks, hsSq_sum_blocks X]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact tracelessPart_hsSq_le (matrixBlock X i j)

end Research.QuantumHSCompression
