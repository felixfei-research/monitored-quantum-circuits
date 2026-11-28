import Research.HaarChoiCore
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Protected edge factors and genuine Hilbert--Schmidt / trace quantities

All states and contractions below are actual finite complex matrices. A
selected collection of edge tensors is kept separate from the remaining
edge factors by its coefficient indices. Tracing the opposite endpoints
and conditioning arbitrary operations on the remaining factor is computed
directly. The purity estimate is not assumed.
-/

namespace Research.QuantumCutCore

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Kronecker
open Research.HaarChoiCore

abbrev Mat (n : Type*) := Matrix n n ℂ

noncomputable def hsSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ := Research.BornConservation.bornWeight A

noncomputable def realTrace {n : Type*} [Fintype n] (A : Mat n) : ℝ :=
  (Matrix.trace A).re

theorem hsSq_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : 0 ≤ hsSq A :=
  Research.BornConservation.bornWeight_nonneg A

theorem trace_gram {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : Matrix.trace (A * A.conjTranspose) = (hsSq A : ℂ) :=
  Research.BornConservation.trace_reference A

theorem realTrace_gram {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : realTrace (A * A.conjTranspose) = hsSq A := by
  rw [realTrace, trace_gram]
  rfl

theorem hsSq_hermitian {n : Type*} [Fintype n] {A : Mat n}
    (hA : A.IsHermitian) : hsSq A = realTrace (A * A) := by
  rw [← realTrace_gram A, hA.eq]

theorem hsSq_kronecker {m n a b : Type*}
    [Fintype m] [Fintype n] [Fintype a] [Fintype b]
    (A : Matrix m n ℂ) (B : Matrix a b ℂ) :
    hsSq (A ⊗ₖ B) = hsSq A * hsSq B := by
  have h : ((hsSq (A ⊗ₖ B) : ℝ) : ℂ) = ((hsSq A * hsSq B : ℝ) : ℂ) := by
    rw [← trace_gram, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, trace_gram, trace_gram, Complex.ofReal_mul]
  exact_mod_cast h

theorem hsSq_real_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℂ) : hsSq (c • A) = c ^ 2 * hsSq A := by
  unfold hsSq Research.BornConservation.bornWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Complex.normSq ((c : ℂ) * A i j) = _
  rw [Complex.normSq_mul, Complex.normSq_ofReal, pow_two]

private theorem realTrace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ realTrace (A * B) := by
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := (hA.mul_mul_conjTranspose_same Y).trace_nonneg
  apply Complex.nonneg_iff.mp at h
  unfold realTrace
  rw [hY, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact h.1

private theorem trace_domination {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n} (hA : A.PosSemidef) :
    (realTrace A • (1 : Mat n) - A).PosSemidef := by
  have hle : A ≤ algebraMap ℝ (Mat n) (realTrace A) := by
    apply le_algebraMap_of_spectrum_le (ha := hA.isHermitian)
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have ht : realTrace A = ∑ j, hA.isHermitian.eigenvalues j := by
      simp [realTrace, hA.isHermitian.trace_eq_sum_eigenvalues]
    rw [ht]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  simpa only [Algebra.algebraMap_eq_smul_one] using hle

/-- Purity at most one is proved for the actual normalized positive matrix,
including mixed conditional states. -/
theorem purity_le_trace_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n} (hA : A.PosSemidef) : hsSq A ≤ realTrace A ^ 2 := by
  have h := realTrace_mul_nonneg hA (trace_domination hA)
  rw [mul_sub, Matrix.mul_smul, mul_one] at h
  simp only [realTrace, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  rw [hsSq_hermitian hA.isHermitian]
  unfold realTrace
  nlinarith

theorem normalized_purity_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Mat n} (hA : A.PosSemidef) (htr : realTrace A = 1) : hsSq A ≤ 1 := by
  simpa [htr] using purity_le_trace_sq hA

/-- The trace norm is the trace of the positive square root of A†A.
This is not mathlib's default matrix norm. -/
noncomputable def traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Mat n) : ℝ := realTrace (CFC.sqrt (A.conjTranspose * A))

theorem traceNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Mat n) : 0 ≤ traceNorm A := by
  have hS : (CFC.sqrt (A.conjTranspose * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp hS.trace_nonneg).1

/-- The genuine trace/HS comparison is derived from the positive square root,
finite Cauchy--Schwarz and its square identity. -/
theorem traceNorm_sq_le_card_hsSq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Mat n) : traceNorm A ^ 2 ≤ Fintype.card n * hsSq A := by
  let S := CFC.sqrt (A.conjTranspose * A)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hdiag : (∑ i, (S i i).re ^ 2) ≤ hsSq S := by
    apply Finset.sum_le_sum
    intro i _
    have hle : Complex.normSq (S i i) ≤ ∑ j, Complex.normSq (S i j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hre : (S i i).re ^ 2 ≤ Complex.normSq (S i i) := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (S i i).im]
    exact hre.trans hle
  have hsq : hsSq S = hsSq A := by
    rw [hsSq_hermitian hS.isHermitian]
    have hSS : S * S = A.conjTranspose * A :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
    rw [hSS, realTrace, Matrix.trace_mul_comm, trace_gram]
    rfl
  have hcs : (∑ i, (S i i).re) ^ 2 ≤
      (Fintype.card n : ℝ) * ∑ i, (S i i).re ^ 2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : n => (1 : ℝ)) (fun i => (S i i).re))
  have htr : traceNorm A = ∑ i, (S i i).re := by
    simp [traceNorm, realTrace, Matrix.trace, S]
  rw [htr]
  exact hcs.trans ((mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)).trans_eq
    (by rw [hsq]))

theorem traceNorm_le_sqrt_card_mul_hs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Mat n) : traceNorm A ≤ Real.sqrt (Fintype.card n) * Real.sqrt (hsSq A) := by
  have h := traceNorm_sq_le_card_hsSq A
  have hdim : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  have hhs := hsSq_nonneg A
  have hs1 := Real.sq_sqrt hdim
  have hs2 := Real.sq_sqrt hhs
  have hprod : (Real.sqrt (Fintype.card n) * Real.sqrt (hsSq A)) ^ 2 =
      Fintype.card n * hsSq A := by rw [mul_pow, hs1, hs2]
  nlinarith [traceNorm_nonneg A, Real.sqrt_nonneg (Fintype.card n),
    Real.sqrt_nonneg (hsSq A),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card n)) (Real.sqrt_nonneg (hsSq A))]

/-- Tensor product in endpoint coordinates. Its entry is the product of
the entries of the genuine individual edge matrices. -/
noncomputable def edgeTensor {E α : Type*} [Fintype E] [DecidableEq E]
    (A : E → Mat α) : Mat (E → α) := fun x y => ∏ e, A e (x e) (y e)

theorem edgeTensor_conjTranspose {E α : Type*} [Fintype E] [DecidableEq E]
    (A : E → Mat α) : (edgeTensor A).conjTranspose =
      edgeTensor (fun e => (A e).conjTranspose) := by
  ext x y
  simp [edgeTensor, Matrix.conjTranspose_apply]

/-- All intermediate endpoint indices are actually summed. -/
theorem edgeTensor_mul {E α : Type*} [Fintype E] [DecidableEq E] [Fintype α]
    (A B : E → Mat α) : edgeTensor A * edgeTensor B =
      edgeTensor (fun e => A e * B e) := by
  classical
  ext x y
  simp only [edgeTensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun e z => A e (x e) z * B e z (y e))).symm

theorem edgeTensor_trace {E α : Type*} [Fintype E] [DecidableEq E] [Fintype α]
    (A : E → Mat α) : Matrix.trace (edgeTensor A) = ∏ e, Matrix.trace (A e) := by
  classical
  simp only [edgeTensor, Matrix.trace, Matrix.diag_apply]
  exact (Fintype.prod_sum (fun e z => A e z z)).symm

theorem edgeTensor_hsSq {E α : Type*} [Fintype E] [DecidableEq E] [Fintype α]
    (A : E → Mat α) : hsSq (edgeTensor A) = ∏ e, hsSq (A e) := by
  classical
  have h : ((hsSq (edgeTensor A) : ℝ) : ℂ) = ((∏ e, hsSq (A e) : ℝ) : ℂ) := by
    rw [← trace_gram, edgeTensor_conjTranspose, edgeTensor_mul, edgeTensor_trace]
    simp only [trace_gram, Complex.ofReal_prod]
  exact_mod_cast h

/-- Coefficient matrix of the actual q-dimensional Bell or retained-label
edge in the manuscript, with the same normalization as HaarChoiCore. -/
noncomputable def edgeMatrix {q : ℕ} (m : Option (Fin q)) : Mat (Fin q) :=
  edgeCoeff m

noncomputable def edgeMarginal {q : ℕ} (m : Option (Fin q)) : Mat (Fin q) :=
  edgeMatrix m * (edgeMatrix m).conjTranspose

theorem edgeMarginal_eq_diagonal {q : ℕ} (m : Option (Fin q)) :
    edgeMarginal m = Matrix.diagonal (fun a =>
      match m with
      | none => (q : ℂ)⁻¹
      | some b => if a = b then 1 else 0) := by
  have hr : (rootDim q)⁻¹ * star ((rootDim q)⁻¹) = (q : ℂ)⁻¹ := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_inv,
      rootDim_normSq, Complex.ofReal_inv, Complex.ofReal_natCast]
  cases m with
  | none =>
    ext a b
    simp only [edgeMarginal, edgeMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      edgeCoeff, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst b
      simpa only [apply_ite, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, map_inv₀] using hr
    · simp [hab, apply_ite, ite_mul]
  | some c =>
    ext a b
    simp only [edgeMarginal, edgeMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      edgeCoeff, Matrix.diagonal_apply]
    by_cases hac : a = c
    · subst a
      by_cases hbc : b = c
      · subst b
        simp
      · simp [hbc, Ne.symm hbc]
    · simp [hac]

theorem edgeMarginal_trace {q : ℕ} (hq : 0 < q) (m : Option (Fin q)) :
    Matrix.trace (edgeMarginal m) = 1 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  rw [edgeMarginal_eq_diagonal, Matrix.trace_diagonal]
  cases m with
  | none => simp [hqC]
  | some c => simp

theorem hsSq_diagonal {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℂ) :
    hsSq (Matrix.diagonal f) = ∑ a, Complex.normSq (f a) := by
  simp [hsSq, Research.BornConservation.bornWeight, Matrix.diagonal_apply, apply_ite]

theorem edgeMarginal_purity {q : ℕ} (hq : 0 < q) (m : Option (Fin q)) :
    hsSq (edgeMarginal m) = if m = none then (q : ℝ)⁻¹ else 1 := by
  rw [edgeMarginal_eq_diagonal, hsSq_diagonal]
  cases m with
  | none =>
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    simp only [Complex.normSq_inv, Complex.normSq_natCast, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, if_true]
    field_simp
  | some c => simp

noncomputable def cutAmplitude {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (m : E → Option (Fin q)) : Mat (E → Fin q) :=
  edgeTensor (fun e => edgeMatrix (m e))

noncomputable def cutDensity {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (m : E → Option (Fin q)) : Mat (E → Fin q) :=
  cutAmplitude m * (cutAmplitude m).conjTranspose

noncomputable def survivingCutCount {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (m : E → Option (Fin q)) : ℕ :=
  (Finset.univ.filter (fun e => m e = none)).card

/-- Tracing the opposite endpoints of the tensor product gives the product
of the actual one-edge marginals, by a finite sum calculation. -/
theorem cutDensity_factorization {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (m : E → Option (Fin q)) :
    cutDensity m = edgeTensor (fun e => edgeMarginal (m e)) := by
  rw [cutDensity, cutAmplitude, edgeTensor_conjTranspose, edgeTensor_mul]
  rfl

theorem cutDensity_posSemidef {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (m : E → Option (Fin q)) : (cutDensity m).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem cutDensity_trace {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (hq : 0 < q) (m : E → Option (Fin q)) : Matrix.trace (cutDensity m) = 1 := by
  rw [cutDensity_factorization, edgeTensor_trace]
  simp only [edgeMarginal_trace hq, Finset.prod_const_one]

/-- The q^{-u} factor is obtained from the actual Bell/product edge tensors,
not supplied as a purity hypothesis. -/
theorem cutDensity_purity {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (hq : 0 < q) (m : E → Option (Fin q)) :
    hsSq (cutDensity m) = (q : ℝ)⁻¹ ^ survivingCutCount m := by
  classical
  rw [cutDensity_factorization, edgeTensor_hsSq]
  simp only [edgeMarginal_purity hq]
  rw [Finset.prod_ite]
  simp [survivingCutCount]

/-- Actual pure resource coefficients, with all selected cut edges and the
remaining pure factors retained. The latter may include other endpoints
that are also about to be traced, so its retained marginal may be mixed. -/
noncomputable def resourceCoefficients {E N D : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (m : E → Option (Fin q)) (χ : Matrix N D ℂ) :
    Matrix ((E → Fin q) × N) ((E → Fin q) × D) ℂ :=
  cutAmplitude m ⊗ₖ χ

/-- Trace the opposite selected endpoints and the discarded internal factors.
This computes the protected-cut tensor factorization from pure coefficients. -/
theorem resource_marginal_factorization {E N D : Type*}
    [Fintype E] [DecidableEq E] [Fintype D] {q : ℕ} (m : E → Option (Fin q)) (χ : Matrix N D ℂ) :
    resourceCoefficients m χ * (resourceCoefficients m χ).conjTranspose =
      cutDensity m ⊗ₖ (χ * χ.conjTranspose) := by
  rw [resourceCoefficients, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

/-- An actual Kraus matrix acting on the remaining coordinates leaves every
protected cut endpoint untouched, including for mixed internal marginals. -/
theorem protected_kraus_action {E N D O : Type*}
    [Fintype E] [DecidableEq E] [Fintype N] {q : ℕ} (m : E → Option (Fin q))
    (χ : Matrix N D ℂ) (K : Matrix O N ℂ) :
    ((1 : Mat (E → Fin q)) ⊗ₖ K) * resourceCoefficients m χ =
      resourceCoefficients m (K * χ) := by
  rw [resourceCoefficients, resourceCoefficients, ← Matrix.mul_kronecker_mul, one_mul]

/-- Splitting the edge labels is an actual basis equivalence. The tensor
factorization for a selected edge subset follows from the original product
formula, rather than from an asserted state factorization. -/
theorem edgeTensor_split {E α : Type*} [Fintype E] [DecidableEq E]
    (P : E → Prop) [DecidablePred P] (A : E → Mat α) :
    (edgeTensor A).submatrix
      (Equiv.piEquivPiSubtypeProd P (fun _ => α)).symm
      (Equiv.piEquivPiSubtypeProd P (fun _ => α)).symm =
      edgeTensor (fun e : {e // P e} => A e) ⊗ₖ
        edgeTensor (fun e : {e // ¬ P e} => A e) := by
  ext x y
  simp only [Matrix.submatrix_apply, edgeTensor]
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    simp [e.property]
  · apply Finset.prod_congr rfl
    intro e _
    simp [e.property]

theorem realTrace_real_smul {n : Type*} [Fintype n] (c : ℝ) (A : Mat n) :
    realTrace (c • A) = c * realTrace A := by
  simp [realTrace, Matrix.trace_smul, Complex.real_smul, Complex.mul_re]

noncomputable def normalizedGram {N D : Type*} [Fintype N] [Fintype D]
    (A : Matrix N D ℂ) : Mat N :=
  (hsSq A)⁻¹ • (A * A.conjTranspose)

theorem normalizedGram_posSemidef {N D : Type*} [Fintype N] [Fintype D]
    (A : Matrix N D ℂ) : (normalizedGram A).PosSemidef := by
  exact (Matrix.posSemidef_self_mul_conjTranspose A).smul
    (inv_nonneg.mpr (hsSq_nonneg A))

theorem normalizedGram_trace {N D : Type*} [Fintype N] [Fintype D]
    (A : Matrix N D ℂ) (hA : hsSq A ≠ 0) : realTrace (normalizedGram A) = 1 := by
  rw [normalizedGram, realTrace_real_smul, realTrace_gram, inv_mul_cancel₀ hA]

theorem normalizedGram_purity_le_one {N D : Type*} [Fintype N] [Fintype D]
    [DecidableEq N] (A : Matrix N D ℂ) (hA : hsSq A ≠ 0) :
    hsSq (normalizedGram A) ≤ 1 :=
  normalized_purity_le_one (normalizedGram_posSemidef A) (normalizedGram_trace A hA)

theorem cutAmplitude_mass {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    (hq : 0 < q) (m : E → Option (Fin q)) : hsSq (cutAmplitude m) = 1 := by
  have h := cutDensity_trace hq m
  rw [cutDensity, trace_gram] at h
  exact_mod_cast h

theorem resourceCoefficients_mass {E N D : Type*} [Fintype E] [DecidableEq E]
    [Fintype N] [Fintype D] {q : ℕ} (hq : 0 < q) (m : E → Option (Fin q))
    (A : Matrix N D ℂ) : hsSq (resourceCoefficients m A) = hsSq A := by
  rw [resourceCoefficients, hsSq_kronecker, cutAmplitude_mass hq m, one_mul]

/-- The full output is normalized by its actual Born density. This density
is proved to equal the internal density because every cut edge is normalized. -/
theorem protected_conditional_factorization {E N D : Type*}
    [Fintype E] [DecidableEq E] [Fintype N] [Fintype D] {q : ℕ}
    (hq : 0 < q) (m : E → Option (Fin q)) (A : Matrix N D ℂ) :
    normalizedGram (resourceCoefficients m A) = cutDensity m ⊗ₖ normalizedGram A := by
  rw [normalizedGram, resourceCoefficients_mass hq m A,
    resource_marginal_factorization, normalizedGram, Matrix.kronecker_smul]

/-- Protected-cut conditional purity for arbitrary remaining factors and
arbitrary actual local Kraus output coefficients. The surviving-edge count
and the internal normalized purity bound are both proved upstream. -/
theorem protected_conditional_purity {E N D : Type*}
    [Fintype E] [DecidableEq E] [Fintype N] [Fintype D] [DecidableEq N] {q : ℕ}
    (hq : 0 < q) (m : E → Option (Fin q)) (A : Matrix N D ℂ)
    (hA : hsSq A ≠ 0) :
    hsSq (normalizedGram (resourceCoefficients m A)) ≤
      (q : ℝ)⁻¹ ^ survivingCutCount m := by
  rw [protected_conditional_factorization hq m A, hsSq_kronecker, cutDensity_purity hq m]
  exact (mul_le_mul_of_nonneg_left (normalizedGram_purity_le_one A hA)
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) _)).trans_eq (mul_one _)

/-- The same estimate after an explicitly applied free-region operation.
Neither a conditional factorization nor a purity bound is a premise. -/
theorem protected_kraus_conditional_purity {E N D O : Type*}
    [Fintype E] [DecidableEq E] [Fintype N] [Fintype D] [Fintype O]
    [DecidableEq O] {q : ℕ} (hq : 0 < q) (m : E → Option (Fin q))
    (χ : Matrix N D ℂ) (K : Matrix O N ℂ) (hK : hsSq (K * χ) ≠ 0) :
    hsSq (normalizedGram (((1 : Mat (E → Fin q)) ⊗ₖ K) *
      resourceCoefficients m χ)) ≤ (q : ℝ)⁻¹ ^ survivingCutCount m := by
  rw [protected_kraus_action]
  exact protected_conditional_purity hq m (K * χ) hK

open MeasureTheory in
/-- The integrated trace/HS comparison on a probability space. The two
integrability conditions describe membership in the stated L¹/L² spaces;
the norm inequality itself is derived, including the probability-space
Cauchy--Schwarz step. -/
theorem integral_traceNorm_sq_le {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Mat n) (hY : Integrable (fun ω => traceNorm (Y ω)) μ)
    (hHS : Integrable (fun ω => hsSq (Y ω)) μ) :
    (∫ ω, traceNorm (Y ω) ∂μ) ^ 2 ≤
      (Fintype.card n : ℝ) * ∫ ω, hsSq (Y ω) ∂μ := by
  let f : Ω → ℝ := fun ω => traceNorm (Y ω)
  change Integrable f μ at hY
  have hf2 : Integrable (fun ω => f ω ^ 2) μ := by
    apply (hHS.const_mul (Fintype.card n : ℝ)).mono'
      (hY.aestronglyMeasurable.pow 2)
    filter_upwards [] with ω
    change ‖f ω ^ 2‖ ≤ (Fintype.card n : ℝ) * hsSq (Y ω)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact traceNorm_sq_le_card_hsSq (Y ω)
  let c : ℝ := ∫ ω, f ω ∂μ
  have hvar := integral_nonneg (μ := μ) (fun ω => sq_nonneg (f ω - c))
  have heq : (fun ω => (f ω - c) ^ 2) =
      fun ω => (f ω ^ 2 - (2 * c) * f ω) + c ^ 2 := by
    funext ω
    ring
  have hsub : Integrable (fun ω => f ω ^ 2 - (2 * c) * f ω) μ :=
    hf2.sub (hY.const_mul (2 * c))
  rw [heq, integral_add hsub (integrable_const (c ^ 2)),
    integral_sub hf2 (hY.const_mul (2 * c)), integral_const_mul] at hvar
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hvar
  have hu := integral_mono hf2 (hHS.const_mul (Fintype.card n : ℝ))
    (fun ω => traceNorm_sq_le_card_hsSq (Y ω))
  rw [integral_const_mul] at hu
  change c ^ 2 ≤ _
  change 0 ≤ (∫ ω, f ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hvar
  nlinarith

open MeasureTheory in
theorem integral_traceNorm_le_sqrt_card_mul_L2 {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Mat n) (hY : Integrable (fun ω => traceNorm (Y ω)) μ)
    (hHS : Integrable (fun ω => hsSq (Y ω)) μ) :
    (∫ ω, traceNorm (Y ω) ∂μ) ≤
      Real.sqrt (Fintype.card n) * Real.sqrt (∫ ω, hsSq (Y ω) ∂μ) := by
  have h := integral_traceNorm_sq_le μ Y hY hHS
  have hi : 0 ≤ (∫ ω, hsSq (Y ω) ∂μ) := integral_nonneg (fun ω => hsSq_nonneg (Y ω))
  have hdim : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  have hprod : (Real.sqrt (Fintype.card n) * Real.sqrt (∫ ω, hsSq (Y ω) ∂μ)) ^ 2 =
      Fintype.card n * ∫ ω, hsSq (Y ω) ∂μ := by
    rw [mul_pow, Real.sq_sqrt hdim, Real.sq_sqrt hi]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (Fintype.card n))
    (Real.sqrt_nonneg (∫ ω, hsSq (Y ω) ∂μ))]

end Research.QuantumCutCore
