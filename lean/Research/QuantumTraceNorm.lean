import Research.QuantumCutCore

/-!
# Genuine trace-norm triangle inequalities for Hermitian quantum expansions

The norm is still Tr sqrt(A†A). A finite spectral construction identifies
its positive absolute value and proves the order-envelope bound. This
supplies the triangle inequality for the Hermitian cylinder terms without
ever replacing the trace norm by the default norm on matrices.
-/

namespace Research.QuantumTraceNorm

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Research.QuantumCutCore

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def hermitianAbs (A : Mat n) (hA : A.IsHermitian) : Mat n :=
  (hA.eigenvectorUnitary : Mat n) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Mat n).conjTranspose

private theorem diagonal_abs_pos (A : Mat n) (hA : A.IsHermitian) :
    (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ ((|hA.eigenvalues i| : ℝ) : ℂ)
  exact_mod_cast abs_nonneg (hA.eigenvalues i)

theorem hermitianAbs_posSemidef (A : Mat n) (hA : A.IsHermitian) :
    (hermitianAbs A hA).PosSemidef :=
  (diagonal_abs_pos A hA).mul_mul_conjTranspose_same _

private theorem unitary_conjugate_mul (U : Matrix.unitaryGroup n ℂ) (X Y : Mat n) :
    (U.val * X * U.val.conjTranspose) * (U.val * Y * U.val.conjTranspose) =
      U.val * (X * Y) * U.val.conjTranspose := by
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  calc
    _ = U.val * (X * (U.val.conjTranspose * U.val) * Y) * U.val.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one]

theorem hermitianAbs_sq (A : Mat n) (hA : A.IsHermitian) :
    hermitianAbs A hA * hermitianAbs A hA = A * A := by
  let D : Mat n := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hrep : A = hA.eigenvectorUnitary.val * D *
      hA.eigenvectorUnitary.val.conjTranspose := hA.spectral_theorem
  have hdiag :
      Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
        Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) = D * D := by
    rw [Matrix.diagonal_mul_diagonal]
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast (show |hA.eigenvalues i| * |hA.eigenvalues i| =
      hA.eigenvalues i * hA.eigenvalues i by nlinarith [sq_abs (hA.eigenvalues i)])
  rw [hermitianAbs, unitary_conjugate_mul, hdiag]
  calc
    _ = (hA.eigenvectorUnitary.val * D * hA.eigenvectorUnitary.val.conjTranspose) *
        (hA.eigenvectorUnitary.val * D * hA.eigenvectorUnitary.val.conjTranspose) :=
      (unitary_conjugate_mul _ D D).symm
    _ = A * A := congrArg₂ (fun X Y : Mat n => X * Y) hrep.symm hrep.symm

theorem sqrt_gram_eq_hermitianAbs (A : Mat n) (hA : A.IsHermitian) :
    CFC.sqrt (A.conjTranspose * A) = hermitianAbs A hA := by
  apply (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    (hermitianAbs_posSemidef A hA).nonneg).mpr
  rw [hermitianAbs_sq, hA.eq]

private theorem realTrace_unitary_conjugate (U : Matrix.unitaryGroup n ℂ) (X : Mat n) :
    realTrace (U.val * X * U.val.conjTranspose) = realTrace X := by
  unfold realTrace
  rw [Matrix.trace_mul_cycle]
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  rw [hU, one_mul]

theorem traceNorm_eq_sum_abs_eigenvalues (A : Mat n) (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  rw [traceNorm, sqrt_gram_eq_hermitianAbs A hA, hermitianAbs,
    realTrace_unitary_conjugate]
  simp [realTrace, Matrix.trace_diagonal]

theorem hermitianAbs_sub_posSemidef (A : Mat n) (hA : A.IsHermitian) :
    (hermitianAbs A hA - A).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => ((|hA.eigenvalues i| - hA.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((|hA.eigenvalues i| - hA.eigenvalues i : ℝ) : ℂ)
    exact_mod_cast sub_nonneg.mpr (le_abs_self (hA.eigenvalues i))
  have h := hd.mul_mul_conjTranspose_same hA.eigenvectorUnitary.val
  have hrep : A = hA.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        hA.eigenvectorUnitary.val.conjTranspose := hA.spectral_theorem
  convert h using 1
  calc
    hermitianAbs A hA - A = hermitianAbs A hA -
        (hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          hA.eigenvectorUnitary.val.conjTranspose) := congrArg (fun X => hermitianAbs A hA - X) hrep
    _ = _ := by
      simp only [hermitianAbs, ← Matrix.sub_mul, ← Matrix.mul_sub,
        ← Matrix.diagonal_sub, Complex.ofReal_sub]

theorem hermitianAbs_add_posSemidef (A : Mat n) (hA : A.IsHermitian) :
    (hermitianAbs A hA + A).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => ((|hA.eigenvalues i| + hA.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ((|hA.eigenvalues i| + hA.eigenvalues i : ℝ) : ℂ)
    have hi : 0 ≤ |hA.eigenvalues i| + hA.eigenvalues i := by
      linarith [neg_le_abs (hA.eigenvalues i)]
    exact_mod_cast hi
  have h := hd.mul_mul_conjTranspose_same hA.eigenvectorUnitary.val
  have hrep : A = hA.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        hA.eigenvectorUnitary.val.conjTranspose := hA.spectral_theorem
  convert h using 1
  calc
    hermitianAbs A hA + A = hermitianAbs A hA +
        (hA.eigenvectorUnitary.val * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          hA.eigenvectorUnitary.val.conjTranspose) := congrArg (fun X => hermitianAbs A hA + X) hrep
    _ = _ := by
      simp only [hermitianAbs, ← Matrix.add_mul, ← Matrix.mul_add,
        ← Matrix.diagonal_add, Complex.ofReal_add]

private theorem psd_diagonal_re_nonneg {A : Mat n} (hA : A.PosSemidef) (i : n) :
    0 ≤ (A i i).re := by
  simpa [← Pi.single_star] using hA.re_dotProduct_nonneg (Pi.single i (1 : ℂ))

/-- An order envelope B±A≥0 controls the actual trace norm of Hermitian A.
This is obtained by summing scalar diagonal bounds in A's eigenbasis. -/
theorem traceNorm_le_realTrace_of_envelope (A B : Mat n) (hA : A.IsHermitian)
    (hm : (B - A).PosSemidef) (hp : (B + A).PosSemidef) :
    traceNorm A ≤ realTrace B := by
  let U := hA.eigenvectorUnitary
  let C : Mat n := U.val.conjTranspose * B * U.val
  have hdiag : U.val.conjTranspose * A * U.val =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := hA.star_mul_self_mul_eq_diagonal
  have hm' : (C - Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).PosSemidef := by
    simpa only [C, Matrix.mul_sub, Matrix.sub_mul, hdiag]
      using hm.conjTranspose_mul_mul_same U.val
  have hp' : (C + Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).PosSemidef := by
    simpa only [C, Matrix.mul_add, Matrix.add_mul, hdiag]
      using hp.conjTranspose_mul_mul_same U.val
  have hi (i : n) : |hA.eigenvalues i| ≤ (C i i).re := by
    have hm0 := psd_diagonal_re_nonneg hm' i
    have hp0 := psd_diagonal_re_nonneg hp' i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, if_true,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hm0 hp0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [traceNorm_eq_sum_abs_eigenvalues A hA]
  calc
    _ ≤ ∑ i, (C i i).re := Finset.sum_le_sum (fun i _ => hi i)
    _ = realTrace C := by simp [realTrace, Matrix.trace]
    _ = realTrace B := by
      unfold C realTrace
      rw [Matrix.trace_mul_cycle]
      have hU : U.val * U.val.conjTranspose = 1 := U.prop.2
      rw [hU, one_mul]

/-- The matrix triangle inequality needed for the signed interface expansion,
with its actual Hermitian terms and the genuine trace norm. -/
theorem traceNorm_add_le (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  have hm : ((hermitianAbs A hA + hermitianAbs B hB) - (A + B)).PosSemidef := by
    convert (hermitianAbs_sub_posSemidef A hA).add
      (hermitianAbs_sub_posSemidef B hB) using 1
    abel
  have hp : ((hermitianAbs A hA + hermitianAbs B hB) + (A + B)).PosSemidef := by
    convert (hermitianAbs_add_posSemidef A hA).add
      (hermitianAbs_add_posSemidef B hB) using 1
    abel
  have h := traceNorm_le_realTrace_of_envelope (A + B) _ (hA.add hB) hm hp
  simpa only [realTrace, Matrix.trace_add, Complex.add_re,
    traceNorm, sqrt_gram_eq_hermitianAbs A hA, sqrt_gram_eq_hermitianAbs B hB] using h

theorem traceNorm_neg (A : Mat n) : traceNorm (-A) = traceNorm A := by
  simp [traceNorm]

@[simp] theorem traceNorm_zero : traceNorm (0 : Mat n) = 0 := by
  simp [traceNorm, realTrace]

/-- Faithfulness of the actual Schatten one-norm. -/
theorem traceNorm_eq_zero_iff (A : Mat n) : traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    let S := CFC.sqrt (A.conjTranspose * A)
    have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have htr : Matrix.trace S = 0 := by
      apply Complex.ext
      · exact h
      · exact (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm
    have hz := hS.trace_eq_zero_iff.mp htr
    have hsq : S * S = A.conjTranspose * A :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    have hg : A.conjTranspose * A = 0 := by
      rw [← hsq, hz, mul_zero]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hg
  · rintro rfl
    exact traceNorm_zero

/-- Real homogeneity, proved by uniqueness of the positive matrix square root. -/
theorem traceNorm_real_smul (c : ℝ) (A : Mat n) :
    traceNorm (c • A) = |c| * traceNorm A := by
  let S := CFC.sqrt (A.conjTranspose * A)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsq : S * S = A.conjTranspose * A :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hgram : (c • A).conjTranspose * (c • A) =
      (c * c) • (A.conjTranspose * A) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
  have habs : |c| * |c| = c * c := by nlinarith [sq_abs c]
  have hroot : CFC.sqrt ((c • A).conjTranspose * (c • A)) = |c| • S := by
    apply (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self (c • A)).nonneg
      (hS.smul (abs_nonneg c)).nonneg).mpr
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, habs, hgram]
  rw [traceNorm, hroot, realTrace_real_smul]
  rfl

theorem traceNorm_sum_le {I : Type*} (s : Finset I) (A : I → Mat n)
    (hA : ∀ i ∈ s, (A i).IsHermitian) :
    traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm, realTrace]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hsum : (∑ j ∈ s, A j).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl (fun j hj => (hA j (Finset.mem_insert_of_mem hj)).eq)
    exact (traceNorm_add_le _ _ (hA i (Finset.mem_insert_self i s))
      hsum).trans
      (add_le_add_left (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))) _)

theorem abs_traceNorm_sub_le (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |traceNorm A - traceNorm B| ≤ traceNorm (A - B) := by
  have h₁ := traceNorm_add_le (A - B) B (hA.sub hB) hB
  have h₂ := traceNorm_add_le (B - A) A (hB.sub hA) hA
  have heq : traceNorm (B - A) = traceNorm (A - B) := by
    rw [← neg_sub A B, traceNorm_neg]
  rw [sub_add_cancel] at h₁ h₂
  rw [heq] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Genuine trace norm is continuous along every continuous Hermitian
matrix-valued family. The proof uses the actual HS comparison, not a
substitute matrix norm. -/
theorem continuous_traceNorm_hermitian {Ω : Type*} [TopologicalSpace Ω]
    (Y : Ω → Mat n) (hY : Continuous Y) (hHerm : ∀ ω, (Y ω).IsHermitian) :
    Continuous (fun ω => traceNorm (Y ω)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun ω => Real.sqrt (Fintype.card n) *
      Real.sqrt (hsSq (Y ω - Y x))) := by
    unfold hsSq Research.BornConservation.bornWeight
    fun_prop
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun ω => (show ‖traceNorm (Y ω) - traceNorm (Y x)‖ ≤ traceNorm (Y ω - Y x) by
      simpa only [Real.norm_eq_abs] using abs_traceNorm_sub_le _ _ (hHerm ω) (hHerm x)).trans
        (traceNorm_le_sqrt_card_mul_hs _))
  simpa [ContinuousAt, hsSq, Research.BornConservation.bornWeight] using
    (hc.continuousAt (x := x))

end Research.QuantumTraceNorm
