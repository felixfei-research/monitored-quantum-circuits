import Research.QuantumTraceNorm
import Research.Circuit
import Research.QuantumChannel
import Research.EncodedInput

/-!
# Matrix form of the recovery overlap estimate

The scalar affinity inequality is applied to the actual spectral decomposition
of a positive matrix. Both its square-root overlap and its deviation from the
maximally mixed state are identified with the matrix expressions used in the
paper. The trace norm remains `Re Tr sqrt(A†A)` throughout.
-/

namespace Research.QuantumRecoveryMatrix

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Research.QuantumCutCore Research.QuantumTraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem conjugate_mul (U : Matrix.unitaryGroup n ℂ) (X Y : Mat n) :
    (U.val * X * U.val.conjTranspose) * (U.val * Y * U.val.conjTranspose) =
      U.val * (X * Y) * U.val.conjTranspose := by
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  calc
    _ = U.val * (X * (U.val.conjTranspose * U.val) * Y) * U.val.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one]

theorem realTrace_unitary_conjugate (U : Matrix.unitaryGroup n ℂ) (X : Mat n) :
    realTrace (U.val * X * U.val.conjTranspose) = realTrace X := by
  unfold realTrace
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  rw [Matrix.trace_mul_cycle, hU, one_mul]

theorem traceNorm_unitary_conjugate (U : Matrix.unitaryGroup n ℂ) (A : Mat n) :
    traceNorm (U.val * A * U.val.conjTranspose) = traceNorm A := by
  let S := CFC.sqrt (A.conjTranspose * A)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : S * S = A.conjTranspose * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hstar : (U.val * A * U.val.conjTranspose).conjTranspose =
      U.val * A.conjTranspose * U.val.conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hroot : CFC.sqrt
      ((U.val * A * U.val.conjTranspose).conjTranspose *
        (U.val * A * U.val.conjTranspose)) = U.val * S * U.val.conjTranspose := by
    apply (CFC.sqrt_eq_iff _ _
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      (hS.mul_mul_conjTranspose_same _).nonneg).mpr
    rw [conjugate_mul, hs, hstar, conjugate_mul]
  rw [traceNorm, hroot, realTrace_unitary_conjugate]
  rfl

theorem traceNorm_diagonal_real (x : n → ℝ) :
    traceNorm (Matrix.diagonal (fun i => (x i : ℂ))) = ∑ i, |x i| := by
  let A : Mat n := Matrix.diagonal (fun i => (x i : ℂ))
  let S : Mat n := Matrix.diagonal (fun i => ((|x i| : ℝ) : ℂ))
  have hS : S.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((|x i| : ℝ) : ℂ)
    exact_mod_cast abs_nonneg (x i)
  have hroot : CFC.sqrt (A.conjTranspose * A) = S := by
    apply (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
      hS.nonneg).mpr
    simp only [A, S, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (show |x i| * |x i| = x i * x i by nlinarith [sq_abs (x i)])
  change realTrace (CFC.sqrt (A.conjTranspose * A)) = _
  rw [hroot]
  simp [S, realTrace, Matrix.trace_diagonal]

/-- The spectral absolute deviations equal the genuine matrix trace norm. -/
theorem traceNorm_sub_scalar (A : Mat n) (hA : A.IsHermitian) (c : ℝ) :
    traceNorm (A - c • (1 : Mat n)) = ∑ i, |hA.eigenvalues i - c| := by
  have hd : Matrix.diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) - c • (1 : Mat n) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  have hrep : A - c • (1 : Mat n) =
      hA.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => ((hA.eigenvalues i - c : ℝ) : ℂ)) *
          hA.eigenvectorUnitary.val.conjTranspose := by
    have hU : hA.eigenvectorUnitary.val * hA.eigenvectorUnitary.val.conjTranspose = 1 :=
      hA.eigenvectorUnitary.prop.2
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU]
    exact congrArg (fun X : Mat n => X - c • (1 : Mat n)) hA.spectral_theorem
  rw [hrep, traceNorm_unitary_conjugate, traceNorm_diagonal_real]

theorem traceNorm_transpose_hermitian (A : Mat n) (hA : A.IsHermitian) :
    traceNorm A.transpose = traceNorm A := by
  let S := CFC.sqrt (A.conjTranspose * A)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : S * S = A.conjTranspose * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hroot : CFC.sqrt (A.transpose.conjTranspose * A.transpose) = S.transpose := by
    apply (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      hS.transpose.nonneg).mpr
    rw [← Matrix.transpose_mul, hs, hA.eq, hA.transpose.eq, Matrix.transpose_mul]
  rw [traceNorm, hroot, realTrace, Matrix.trace_transpose]
  rfl

/-- The square root is the positive spectral square root, with no supplied
eigenvalue identification. -/
theorem realTrace_sqrt_eq_sum (A : Mat n) (hA : A.PosSemidef) :
    realTrace (CFC.sqrt A) = ∑ i, Real.sqrt (hA.isHermitian.eigenvalues i) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D : Mat n := Matrix.diagonal
    (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ))
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)
    exact_mod_cast Real.sqrt_nonneg (hA.isHermitian.eigenvalues i)
  have hDsq : D * D = Matrix.diagonal
      (fun i => (hA.isHermitian.eigenvalues i : ℂ)) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hroot : CFC.sqrt A = U.val * D * U.val.conjTranspose := by
    apply (CFC.sqrt_eq_iff _ _ hA.nonneg (hD.mul_mul_conjTranspose_same _).nonneg).mpr
    rw [conjugate_mul, hDsq]
    exact hA.isHermitian.spectral_theorem.symm
  rw [hroot, realTrace_unitary_conjugate]
  simp [D, realTrace, Matrix.trace_diagonal]

/-- The matrix recovery-overlap inequality for an actual density matrix.
Its left side uses Schatten-one distance, and its right side uses the
positive matrix square root, rather than independent scalar variables. -/
theorem density_recovery_overlap {d : ℕ} (hd : 0 < d)
    (ρ : Mat (Fin d)) (hρ : ρ.PosSemidef) (htr : realTrace ρ = 1) :
    1 - traceNorm (ρ - (d : ℝ)⁻¹ • (1 : Mat (Fin d))) ≤
      realTrace (CFC.sqrt ρ) ^ 2 / (d : ℝ) := by
  have hsum : (∑ i, hρ.isHermitian.eigenvalues i) = 1 := by
    simpa only [realTrace, hρ.isHermitian.trace_eq_sum_eigenvalues,
      Complex.re_sum, Complex.ofReal_re] using htr
  rw [traceNorm_sub_scalar, realTrace_sqrt_eq_sum ρ hρ]
  exact Research.Circuit.uniform_recovery_overlap_bound d hd
    hρ.isHermitian.eigenvalues hρ.eigenvalues_nonneg hsum

theorem sqrt_real_smul (c : ℝ) (hc : 0 ≤ c) (A : Mat n) (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  have hS : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  apply (CFC.sqrt_eq_iff _ _ (hA.smul hc).nonneg
    (hS.smul (Real.sqrt_nonneg c)).nonneg).mpr
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hc, CFC.sqrt_mul_sqrt_self A hA.nonneg]

theorem realTrace_sqrt_real_smul_sq (c : ℝ) (hc : 0 ≤ c)
    (A : Mat n) (hA : A.PosSemidef) :
    realTrace (CFC.sqrt (c • A)) ^ 2 = c * realTrace (CFC.sqrt A) ^ 2 := by
  rw [sqrt_real_smul c hc A hA, realTrace_real_smul, mul_pow, Real.sq_sqrt hc]

theorem sqrt_transpose (A : Mat n) (hA : A.PosSemidef) :
    CFC.sqrt A.transpose = (CFC.sqrt A).transpose := by
  have hS : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  apply (CFC.sqrt_eq_iff _ _ hA.transpose.nonneg hS.transpose.nonneg).mpr
  rw [← Matrix.transpose_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Homogeneous recovery inequality, so zero Born branches are included
without assigning a separate normalized state to them. -/
theorem positive_recovery_overlap {d : ℕ} (hd : 0 < d)
    (A : Mat (Fin d)) (hA : A.PosSemidef) :
    realTrace A - traceNorm (A - (realTrace A / (d : ℝ)) • (1 : Mat (Fin d))) ≤
      realTrace (CFC.sqrt A) ^ 2 / (d : ℝ) := by
  let s := realTrace A
  have hs : 0 ≤ s := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  by_cases hz : s = 0
  · have htr : Matrix.trace A = 0 := by
      apply Complex.ext
      · exact hz
      · exact (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm
    have hzero := hA.trace_eq_zero_iff.mp htr
    simp [hzero, realTrace]
  · have hn : (s⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr hs)
    have ht : realTrace (s⁻¹ • A) = 1 := by
      rw [realTrace_real_smul]
      exact inv_mul_cancel₀ hz
    have h := density_recovery_overlap hd (s⁻¹ • A) hn ht
    have heq : s⁻¹ • A - (d : ℝ)⁻¹ • (1 : Mat (Fin d)) =
        s⁻¹ • (A - (s / (d : ℝ)) • (1 : Mat (Fin d))) := by
      rw [smul_sub, smul_smul]
      congr 1
      congr 1
      field_simp
    rw [heq, traceNorm_real_smul, abs_of_nonneg (inv_nonneg.mpr hs),
      realTrace_sqrt_real_smul_sq _ (inv_nonneg.mpr hs) A hA] at h
    calc
      _ = s * (1 - s⁻¹ * traceNorm (A - (s / (d : ℝ)) • (1 : Mat (Fin d)))) := by
        dsimp only [s]
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      _ ≤ s * (s⁻¹ * realTrace (CFC.sqrt A) ^ 2 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left h hs
      _ = _ := by rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- A weighted actual Born branch obeys the matrix recovery estimate, even
when its probability vanishes. -/
theorem born_branch_recovery_overlap {d : ℕ} {Q : Type*} [Fintype Q]
    (hd : 0 < d) (C : Matrix (Fin d) Q ℂ) :
    Research.BornConservation.bornWeight C *
      (1 - traceNorm (Research.BornConservation.normalizedReference C -
        (d : ℝ)⁻¹ • (1 : Mat (Fin d)))) ≤
      realTrace (CFC.sqrt (Research.BornConservation.reference C)) ^ 2 / (d : ℝ) := by
  have h := positive_recovery_overlap hd (Research.BornConservation.reference C)
    (Matrix.posSemidef_self_mul_conjTranspose C)
  have ht : realTrace (Research.BornConservation.reference C) =
      Research.BornConservation.bornWeight C := by
    simp only [realTrace, Research.BornConservation.trace_reference, Complex.ofReal_re]
  have hb : (Research.BornConservation.bornWeight C : ℝ) •
      Research.BornConservation.normalizedReference C = Research.BornConservation.reference C :=
    Research.BornConservation.bornWeight_smul_normalizedReference C
  have heq : Research.BornConservation.reference C -
      (Research.BornConservation.bornWeight C / (d : ℝ)) • (1 : Mat (Fin d)) =
        Research.BornConservation.bornWeight C •
          (Research.BornConservation.normalizedReference C -
            (d : ℝ)⁻¹ • (1 : Mat (Fin d))) := by
    rw [smul_sub, smul_smul, hb, div_eq_mul_inv]
  rw [ht, heq, traceNorm_real_smul,
    abs_of_nonneg (Research.BornConservation.bornWeight_nonneg C)] at h
  simpa only [mul_sub, mul_one] using h

theorem bell_branch_reference {d : ℕ} {Q : Type*} [Fintype Q]
    (A : Matrix Q (Fin d) ℂ) :
    Research.BornConservation.reference
      (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) A) =
        (d : ℝ)⁻¹ • (A.conjTranspose * A).transpose := by
  rw [Research.BornConservation.reference_branch,
    Research.EncodedInput.bellCoefficient_eq_smul_one]
  have hs : (Real.sqrt (d : ℝ) : ℂ)⁻¹ * (Real.sqrt (d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, Research.QuantumChannel.sqrt_dimension_sq]
  simp [smul_smul, hs]
  ext i j
  simp [Complex.real_smul]

/-- Actual Gram square roots associated to a physical Kraus family. -/
noncomputable def positiveKraus {d : ℕ} {Q : Type*} [Fintype Q]
    (A : Matrix Q (Fin d) ℂ) : Mat (Fin d) := CFC.sqrt (A.conjTranspose * A)

theorem positiveKraus_posSemidef {d : ℕ} {Q : Type*} [Fintype Q]
    (A : Matrix Q (Fin d) ℂ) : (positiveKraus A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem positiveKraus_sq {d : ℕ} {Q : Type*} [Fintype Q]
    (A : Matrix Q (Fin d) ℂ) : positiveKraus A ^ 2 = A.conjTranspose * A := by
  rw [pow_two]
  exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg

theorem bell_branch_overlap_eq {d : ℕ} {Q : Type*} [Fintype Q]
    (A : Matrix Q (Fin d) ℂ) :
    realTrace (CFC.sqrt (Research.BornConservation.reference
      (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) A))) ^ 2 /
        (d : ℝ) = realTrace (positiveKraus A) ^ 2 / (d : ℝ) ^ 2 := by
  rw [bell_branch_reference, realTrace_sqrt_real_smul_sq _
    (inv_nonneg.mpr (Nat.cast_nonneg d)) _
    (Matrix.posSemidef_conjTranspose_mul_self A).transpose,
    sqrt_transpose _ (Matrix.posSemidef_conjTranspose_mul_self A)]
  simp only [realTrace, Matrix.trace_transpose, positiveKraus]
  ring

theorem positiveKraus_complete {κ Q : Type*} [Fintype κ] [Fintype Q] {d : ℕ}
    (A : κ → Matrix Q (Fin d) ℂ) (hA : ∑ h, (A h).conjTranspose * A h = 1) :
    (∑ h, positiveKraus (A h) ^ 2) = 1 := by
  simpa only [positiveKraus_sq] using hA

/-- The actual Bell fidelity of the positive-Gram Kraus channel is bounded
by the true Born-record trace deviation of the original physical instrument.
This does not presume the construction of a branchwise polar decoder. -/
theorem physical_positiveKraus_infidelity_bound
    {κ Q : Type*} [Fintype κ] [Fintype Q] {d : ℕ} (hd : 0 < d)
    (A : κ → Matrix Q (Fin d) ℂ) (hA : ∑ h, (A h).conjTranspose * A h = 1) :
    1 - (Research.QuantumChannel.entanglementFidelity (fun h => positiveKraus (A h))).re ≤
      ∑ h, Research.BornConservation.bornWeight
        (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)) *
          traceNorm (Research.BornConservation.normalizedReference
            (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)) -
              (d : ℝ)⁻¹ • (1 : Mat (Fin d))) := by
  have hf := congrArg Complex.re
    (Research.QuantumChannel.entanglementFidelity_trace_formula hd (fun h => positiveKraus (A h)))
  simp only [Complex.ofReal_re] at hf
  have htrace (h : κ) : Complex.normSq (Matrix.trace (positiveKraus (A h))) =
      realTrace (positiveKraus (A h)) ^ 2 := by
    have him := (Complex.nonneg_iff.mp (positiveKraus_posSemidef (A h)).trace_nonneg).2.symm
    simp [Complex.normSq_apply, him, realTrace, pow_two]
  simp_rw [htrace] at hf
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun h _ => born_branch_recovery_overlap hd
      (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)))
  simp_rw [bell_branch_overlap_eq, mul_sub, mul_one] at hs
  rw [Finset.sum_sub_distrib,
    Research.BornConservation.sum_bornWeight_branch_eq_one
      (Research.EncodedInput.bellCoefficient d) A hA
      (Research.EncodedInput.bellCoefficient_bornWeight hd), ← hf] at hs
  linarith

end Research.QuantumRecoveryMatrix
