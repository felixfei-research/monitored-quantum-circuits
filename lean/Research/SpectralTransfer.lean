import Research.SpectralKyFan

/-!
# Trace-norm spectral transfer inequalities for actual matrices

The half-trace-norm estimate is proved for arbitrary quantum effects using
the actual Hermitian eigenbasis. Combining it with the attained Ky Fan
variational formula gives the unnormalized compression bound needed before
averaging Born densities.
-/

namespace Research.SpectralTransfer

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumRecoveryMatrix
open Research.SpectralKyFan

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem psd_diagonal_re_nonneg {B : Mat n} (hB : B.PosSemidef) (i : n) :
    0 ≤ (B i i).re := by
  simpa [← Pi.single_star] using hB.re_dotProduct_nonneg (Pi.single i (1 : ℂ))

/-- A true positive effect below identity is controlled by the positive
spectral part of a Hermitian matrix. For trace-zero matrices the constant
is exactly one half of the genuine Schatten-one norm. -/
theorem effect_trace_hermitian_bound (H : Mat n) (hH : H.IsHermitian)
    (P : Mat n) (hP : P.PosSemidef) (hP1 : ((1 : Mat n) - P).PosSemidef) :
    realTrace (P * H) ≤ (realTrace H + traceNorm H) / 2 := by
  let U := hH.eigenvectorUnitary
  let B : Mat n := U.val.conjTranspose * P * U.val
  let p : n → ℝ := fun i => (B i i).re
  have hB : B.PosSemidef := hP.conjTranspose_mul_mul_same U.val
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  have hB1 : ((1 : Mat n) - B).PosSemidef := by
    convert hP1.conjTranspose_mul_mul_same U.val using 1
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
  have hp0 : ∀ i, 0 ≤ p i := fun i => psd_diagonal_re_nonneg hB i
  have hp1 : ∀ i, p i ≤ 1 := by
    intro i
    have hi := psd_diagonal_re_nonneg hB1 i
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hi
    exact sub_nonneg.mp hi
  have hval : realTrace (P * H) = ∑ i, p i * hH.eigenvalues i := by
    have hrep : H = U.val * Matrix.diagonal
        (fun i => (hH.eigenvalues i : ℂ)) * U.val.conjTranspose := hH.spectral_theorem
    calc
      _ = realTrace (P * (U.val * Matrix.diagonal
          (fun i => (hH.eigenvalues i : ℂ)) * U.val.conjTranspose)) :=
        congrArg (fun X : Mat n => realTrace (P * X)) hrep
      _ = realTrace (B * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) := by
        unfold B realTrace
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        simp [realTrace, Matrix.trace, Matrix.mul_diagonal, Complex.mul_re, p]
  have hpoint (i : n) : p i * hH.eigenvalues i ≤
      (hH.eigenvalues i + |hH.eigenvalues i|) / 2 := by
    by_cases hi : 0 ≤ hH.eigenvalues i
    · rw [abs_of_nonneg hi]
      have h := mul_le_mul_of_nonneg_right (hp1 i) hi
      nlinarith
    · rw [abs_of_neg (lt_of_not_ge hi)]
      have h := mul_nonpos_of_nonneg_of_nonpos (hp0 i) (le_of_lt (lt_of_not_ge hi))
      linarith
  rw [hval]
  calc
    _ ≤ ∑ i, (hH.eigenvalues i + |hH.eigenvalues i|) / 2 :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, traceNorm_eq_sum_abs_eigenvalues H hH]
      simp [realTrace, hH.trace_eq_sum_eigenvalues]

theorem effect_trace_zero_bound (H : Mat n) (hH : H.IsHermitian) (htr : realTrace H = 0)
    (P : Mat n) (hP : P.PosSemidef) (hP1 : ((1 : Mat n) - P).PosSemidef) :
    realTrace (P * H) ≤ traceNorm H / 2 := by
  simpa only [htr, zero_add] using effect_trace_hermitian_bound H hH P hP hP1

theorem scalar_center_trace_zero (hn : 0 < Fintype.card n) (ρ : Mat n) :
    realTrace (ρ - (realTrace ρ / (Fintype.card n : ℝ)) • (1 : Mat n)) = 0 := by
  have hnR : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [realTrace, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Complex.sub_re, Complex.smul_re, Complex.natCast_re]
  rw [smul_eq_mul, div_mul_cancel₀ _ hnR, sub_self]

/-- The source's R/d plus half-deviation estimate for the actual top-R
eigenvalue mass. This homogeneous form includes unnormalized Born branches. -/
theorem kyFan_uniform_bound (hn : 0 < Fintype.card n)
    (ρ : Mat n) (hρ : ρ.PosSemidef) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan ρ hρ r hr ≤
      (r : ℝ) / Fintype.card n * realTrace ρ +
        traceNorm (ρ - (realTrace ρ / (Fintype.card n : ℝ)) • (1 : Mat n)) / 2 := by
  obtain ⟨P, hP, hP1, hPtr, hval⟩ := kyFan_attained_effect ρ hρ r hr
  let c := realTrace ρ / (Fintype.card n : ℝ)
  let H : Mat n := ρ - c • (1 : Mat n)
  have hH : H.IsHermitian := by
    simp only [H, Matrix.IsHermitian, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one, hρ.isHermitian.eq]
  have hz : realTrace H = 0 := scalar_center_trace_zero hn ρ
  have h := effect_trace_zero_bound H hH hz P hP hP1
  have heq : realTrace (P * H) = realTrace (P * ρ) - c * realTrace P := by
    simp only [H, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      realTrace, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul]
  rw [heq, hval, hPtr] at h
  dsimp only [c, H] at h
  have hscalar : realTrace ρ / (Fintype.card n : ℝ) * (r : ℝ) =
      (r : ℝ) / Fintype.card n * realTrace ρ := by ring
  linarith

end Research.SpectralTransfer
