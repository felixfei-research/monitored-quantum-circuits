import Research.QuantumPolarDecoder

/-!
# Genuine Schatten-one tools for the full diamond estimate

The adjoint invariance and Hermitian-dilation identity below apply to
arbitrary complex matrices. They permit a Hermitian order-envelope estimate
to be lifted without silently restricting the diamond norm's input domain.
-/

namespace Research.QuantumDiamond

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Kronecker Research.QuantumCutCore Research.QuantumTraceNorm
open Research.QuantumPolarDecoder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem spectralInverse_posSemidef (B : Mat n) (hB : B.PosSemidef) :
    (spectralInverse B hB.isHermitian).PosSemidef := by
  unfold spectralInverse spectralMatrix
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ ((hB.isHermitian.eigenvalues i)⁻¹ : ℝ)
  exact_mod_cast inv_nonneg.mpr (hB.eigenvalues_nonneg i)

/-- Equality of the two singular-value trace sums is proved by an explicit
positive square root built from the spectral reciprocal; no SVD or trace-norm
premise is assumed. -/
theorem traceNorm_conjTranspose (A : Mat n) : traceNorm A.conjTranspose = traceNorm A := by
  let B := CFC.sqrt (A.conjTranspose * A)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let C := spectralInverse B hB.isHermitian
  have hC : C.PosSemidef := spectralInverse_posSemidef B hB
  have hs : B ^ 2 = A.conjTranspose * A := by
    rw [pow_two]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hCB : C * B ^ 2 = B := spectralInverse_mul_sq B hB.isHermitian
  have hBC : B ^ 2 * C = B := by
    have h := congrArg Matrix.conjTranspose hCB
    simpa only [pow_two, Matrix.conjTranspose_mul, hB.isHermitian.eq, hC.isHermitian.eq,
      Matrix.mul_assoc] using h
  have hc₁ : A.conjTranspose * (A * C * B) = B ^ 2 := by
    calc
      _ = (A.conjTranspose * A) * C * B := by simp only [Matrix.mul_assoc]
      _ = B ^ 2 * C * B := by rw [← hs]
      _ = B ^ 2 := by rw [hBC, pow_two]
  have hc₂ : (A * C * B).conjTranspose * A = B ^ 2 := by
    have h := congrArg Matrix.conjTranspose hc₁
    simpa only [pow_two, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.isHermitian.eq] using h
  have hcs : (A * C * B).conjTranspose * (A * C * B) = B ^ 2 := by
    calc
      _ = B * (C * (A.conjTranspose * A)) * C * B := by
        simp only [Matrix.conjTranspose_mul, hB.isHermitian.eq, hC.isHermitian.eq,
          Matrix.mul_assoc]
      _ = B * (C * B ^ 2) * C * B := by rw [← hs]
      _ = B ^ 2 * C * B := by rw [hCB, ← pow_two]
      _ = B ^ 2 := by rw [hBC, pow_two]
  have hz : (A - A * C * B).conjTranspose * (A - A * C * B) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hc₁, hc₂, hcs, ← hs]
    abel
  have hf : A * C * B = A := (sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)).symm
  have hf' : B * C * A.conjTranspose = A.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hf
    simpa only [Matrix.conjTranspose_mul, hB.isHermitian.eq, hC.isHermitian.eq,
      Matrix.mul_assoc] using h
  have hS : (A * C * A.conjTranspose).PosSemidef := hC.mul_mul_conjTranspose_same A
  have hSsq : (A * C * A.conjTranspose) * (A * C * A.conjTranspose) =
      A * A.conjTranspose := by
    calc
      _ = A * (C * (A.conjTranspose * A)) * C * A.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = A * (C * B ^ 2) * C * A.conjTranspose := by rw [← hs]
      _ = A * (B * C * A.conjTranspose) := by rw [hCB]; simp only [Matrix.mul_assoc]
      _ = A * A.conjTranspose := by rw [hf']
  have hroot : CFC.sqrt (A * A.conjTranspose) = A * C * A.conjTranspose :=
    (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_self_mul_conjTranspose A).nonneg hS.nonneg).mpr hSsq
  unfold traceNorm realTrace
  rw [Matrix.conjTranspose_conjTranspose, hroot, Matrix.trace_mul_cycle, ← hs, hBC,
    CFC.sqrt_sq B hB.nonneg]

/-- Positive block diagonals are constructed as actual Gram matrices, avoiding
any unproved tensor/order compatibility premise. -/
theorem blockDiagonal_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    (A : Mat n) (B : Mat m) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) B).PosSemidef := by
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSq : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hTq : T * T = B := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  have h := Matrix.posSemidef_conjTranspose_mul_self
    (Matrix.fromBlocks S (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) T)
  simpa only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero, hS.isHermitian.eq, hT.isHermitian.eq,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hSq, hTq] using h

noncomputable def hermitianDilation (X : Mat n) : Mat (n ⊕ n) :=
  Matrix.fromBlocks 0 X X.conjTranspose 0

omit [Fintype n] [DecidableEq n] in
theorem hermitianDilation_isHermitian (X : Mat n) : (hermitianDilation X).IsHermitian := by
  simp only [hermitianDilation, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]

/-- The exact factor two is essential for lifting to arbitrary complex input
without weakening the final diamond constant. -/
theorem traceNorm_hermitianDilation (X : Mat n) :
    traceNorm (hermitianDilation X) = 2 * traceNorm X := by
  let S := CFC.sqrt (X * X.conjTranspose)
  let T := CFC.sqrt (X.conjTranspose * X)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSq : S * S = X * X.conjTranspose :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_self_mul_conjTranspose X).nonneg
  have hTq : T * T = X.conjTranspose * X :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hroot : CFC.sqrt ((hermitianDilation X).conjTranspose * hermitianDilation X) =
      Matrix.fromBlocks S (0 : Mat n) (0 : Mat n) T := by
    apply (CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      (blockDiagonal_posSemidef S T hS hT).nonneg).mpr
    rw [(hermitianDilation_isHermitian X).eq]
    simp only [hermitianDilation, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hSq, hTq]
  calc
    _ = realTrace (Matrix.fromBlocks S (0 : Mat n) (0 : Mat n) T) := by rw [traceNorm, hroot]
    _ = traceNorm X.conjTranspose + traceNorm X := by
      simp only [realTrace, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Complex.add_re,
        traceNorm, Matrix.conjTranspose_conjTranspose, S, T]
    _ = 2 * traceNorm X := by rw [traceNorm_conjTranspose]; ring

/-- A positive trace pairing, proved by a Gram factorization. -/
theorem realTrace_mul_nonneg {A B : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ realTrace (A * B) := by
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h := (hA.mul_mul_conjTranspose_same Y).trace_nonneg
  apply Complex.nonneg_iff.mp at h
  unfold realTrace
  rw [hY, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact h.1

/-- The only dimension scale later used is the trace of the original Gram
matrix, not the trace of its ancillary amplification. -/
theorem trace_domination {A : Mat n} (hA : A.PosSemidef) :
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

theorem realTrace_mul_le_scalar (A G : Mat n) (hA : A.PosSemidef) (c : ℝ)
    (hG : (c • (1 : Mat n) - G).PosSemidef) :
    realTrace (A * G) ≤ c * realTrace A := by
  have h := realTrace_mul_nonneg hA hG
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
  simp only [realTrace, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  exact sub_nonneg.mp h

theorem square_domination (G : Mat n) (hG : G.PosSemidef) (c : ℝ) (hc : 0 ≤ c)
    (hbound : (c • (1 : Mat n) - G).PosSemidef) :
    (c ^ 2 • (1 : Mat n) - G * G).PosSemidef := by
  have hp : (c • (1 : Mat n) + G).PosSemidef :=
    (Matrix.PosSemidef.one.smul hc).add hG
  have hm : (c • (1 : Mat n) - G) * (c • (1 : Mat n) + G) =
      c ^ 2 • (1 : Mat n) - G * G := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul, pow_two]
    abel
  have hm' : (c • (1 : Mat n) + G) * (c • (1 : Mat n) - G) =
      c ^ 2 • (1 : Mat n) - G * G := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_add, smul_smul, pow_two]
    abel
  have hcomm : Commute (c • (1 : Mat n) - G) (c • (1 : Mat n) + G) := hm.trans hm'.symm
  have h := Commute.mul_nonneg hbound.nonneg hp.nonneg hcomm
  rw [hm] at h
  exact Matrix.nonneg_iff_posSemidef.mp h

noncomputable def jordanEnvelope (G H : Mat n) (c : ℝ) : Mat n :=
  c • H + c⁻¹ • (G * H * G)

/-- Explicit positive congruences give the anticommutator envelope. -/
theorem jordanEnvelope_add_posSemidef (G X : Mat n) (hG : G.IsHermitian)
    (hX : X.IsHermitian) (c : ℝ) (hc : 0 < c) :
    (jordanEnvelope G (hermitianAbs X hX) c + (G * X + X * G)).PosSemidef := by
  let H := hermitianAbs X hX
  have hp : (H + X).PosSemidef := hermitianAbs_add_posSemidef X hX
  have hm : (H - X).PosSemidef := hermitianAbs_sub_posSemidef X hX
  have hP : (c • (1 : Mat n) + G).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one, hG.eq]
  have hM : (c • (1 : Mat n) - G).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one, hG.eq]
  have h := ((hp.mul_mul_conjTranspose_same (c • (1 : Mat n) + G)).add
    (hm.mul_mul_conjTranspose_same (c • (1 : Mat n) - G))).smul
      (show 0 ≤ (2 * c)⁻¹ by positivity)
  rw [hP.eq, hM.eq] at h
  convert h using 1
  unfold jordanEnvelope
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
    smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  field_simp
  ring

theorem jordanEnvelope_sub_posSemidef (G X : Mat n) (hG : G.IsHermitian)
    (hX : X.IsHermitian) (c : ℝ) (hc : 0 < c) :
    (jordanEnvelope G (hermitianAbs X hX) c - (G * X + X * G)).PosSemidef := by
  let H := hermitianAbs X hX
  have hp : (H + X).PosSemidef := hermitianAbs_add_posSemidef X hX
  have hm : (H - X).PosSemidef := hermitianAbs_sub_posSemidef X hX
  have hP : (c • (1 : Mat n) + G).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one, hG.eq]
  have hM : (c • (1 : Mat n) - G).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one, hG.eq]
  have h := ((hm.mul_mul_conjTranspose_same (c • (1 : Mat n) + G)).add
    (hp.mul_mul_conjTranspose_same (c • (1 : Mat n) - G))).smul
      (show 0 ≤ (2 * c)⁻¹ by positivity)
  rw [hP.eq, hM.eq] at h
  convert h using 1
  unfold jordanEnvelope
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
    smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  field_simp
  ring

theorem jordanEnvelope_trace_bound (G H : Mat n) (hG : G.PosSemidef)
    (hH : H.PosSemidef) (c : ℝ) (hc : 0 < c)
    (hbound : (c • (1 : Mat n) - G).PosSemidef) :
    realTrace (jordanEnvelope G H c) ≤ 2 * c * realTrace H := by
  have hs := realTrace_mul_le_scalar H (G * G) hH (c ^ 2)
    (square_domination G hG c hc.le hbound)
  have hcyc : realTrace (G * H * G) = realTrace (H * (G * G)) := by
    unfold realTrace
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [jordanEnvelope]
  simp only [realTrace, Matrix.trace_add, Complex.add_re]
  change realTrace (c • H) + realTrace (c⁻¹ • (G * H * G)) ≤ _
  rw [realTrace_real_smul, realTrace_real_smul, hcyc]
  have hi := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le)
  have heq : c⁻¹ * (c ^ 2 * realTrace H) = c * realTrace H := by
    field_simp
  rw [heq] at hi
  dsimp only [realTrace] at hi ⊢
  linarith

section Generator

variable {κ : Type*} [Fintype κ]

noncomputable def krausGram (K : κ → Mat n) : Mat n :=
  ∑ j, (K j).conjTranspose * K j

noncomputable def dissipator (K : κ → Mat n) (X : Mat n) : Mat n :=
  Research.QuantumChannel.krausMap K X -
    (1 / 2 : ℝ) • (krausGram K * X + X * krausGram K)

omit [DecidableEq n] in
theorem krausGram_posSemidef (K : κ → Mat n) : (krausGram K).PosSemidef :=
  Research.QuantumChannel.posSemidef_sum Finset.univ _
    (fun j _ => Matrix.posSemidef_conjTranspose_mul_self (K j))

omit [DecidableEq n] in
theorem krausMap_sub (K : κ → Mat n) (X Y : Mat n) :
    Research.QuantumChannel.krausMap K (X - Y) =
      Research.QuantumChannel.krausMap K X - Research.QuantumChannel.krausMap K Y := by
  simp only [Research.QuantumChannel.krausMap, Matrix.mul_sub, Matrix.sub_mul,
    Finset.sum_sub_distrib]

omit [DecidableEq n] in
theorem krausMap_realTrace (K : κ → Mat n) (X : Mat n) :
    realTrace (Research.QuantumChannel.krausMap K X) = realTrace (X * krausGram K) := by
  unfold Research.QuantumChannel.krausMap krausGram realTrace
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem krausMap_isHermitian (K : κ → Mat n) (X : Mat n) (hX : X.IsHermitian) :
    (Research.QuantumChannel.krausMap K X).IsHermitian := by
  unfold Research.QuantumChannel.krausMap Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun j _ => (Matrix.isHermitian_mul_mul_conjTranspose (K j) hX).eq)

omit [DecidableEq n] in
theorem dissipator_isHermitian (K : κ → Mat n) (X : Mat n) (hX : X.IsHermitian) :
    (dissipator K X).IsHermitian := by
  have hG := (krausGram_posSemidef K).isHermitian
  have hJ : (krausGram K * X + X * krausGram K).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hG.eq, hX.eq]
    exact add_comm _ _
  exact (krausMap_isHermitian K X hX).sub ((IsSelfAdjoint.all (1 / 2 : ℝ)).smul hJ)

/-- The Hermitian estimate is deliberately dimension-free in c, so that
ancillary or 2×2 amplification preserves the sharp prefactor. -/
theorem dissipator_traceNorm_bound_hermitian (K : κ → Mat n) (X : Mat n)
    (hX : X.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hbound : (c • (1 : Mat n) - krausGram K).PosSemidef) :
    traceNorm (dissipator K X) ≤ 2 * c * traceNorm X := by
  let H := hermitianAbs X hX
  let G := krausGram K
  let E := jordanEnvelope G H c
  let F := Research.QuantumChannel.krausMap K H + (1 / 2 : ℝ) • E
  have hH : H.PosSemidef := hermitianAbs_posSemidef X hX
  have hG : G.PosSemidef := krausGram_posSemidef K
  have hPm : (Research.QuantumChannel.krausMap K H -
      Research.QuantumChannel.krausMap K X).PosSemidef := by
    rw [← krausMap_sub]
    exact Research.QuantumChannel.krausMap_posSemidef K (H - X)
      (hermitianAbs_sub_posSemidef X hX)
  have hPp : (Research.QuantumChannel.krausMap K H +
      Research.QuantumChannel.krausMap K X).PosSemidef := by
    rw [← Research.QuantumChannel.krausMap_add]
    exact Research.QuantumChannel.krausMap_posSemidef K (H + X)
      (hermitianAbs_add_posSemidef X hX)
  have hEm : (E - (G * X + X * G)).PosSemidef :=
    jordanEnvelope_sub_posSemidef G X hG.isHermitian hX c hc
  have hEp : (E + (G * X + X * G)).PosSemidef :=
    jordanEnvelope_add_posSemidef G X hG.isHermitian hX c hc
  have hm : (F - dissipator K X).PosSemidef := by
    convert hPm.add (hEp.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)) using 1
    simp only [F, dissipator, G, smul_add]
    abel
  have hp : (F + dissipator K X).PosSemidef := by
    convert hPp.add (hEm.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)) using 1
    simp only [F, dissipator, G, smul_sub]
    abel
  have hnorm := traceNorm_le_realTrace_of_envelope _ F (dissipator_isHermitian K X hX) hm hp
  have hPhi : realTrace (Research.QuantumChannel.krausMap K H) ≤ c * realTrace H := by
    rw [krausMap_realTrace]
    exact realTrace_mul_le_scalar H G hH c hbound
  have hE : realTrace E ≤ 2 * c * realTrace H :=
    jordanEnvelope_trace_bound G H hG hH c hc hbound
  have hF : realTrace F = realTrace (Research.QuantumChannel.krausMap K H) +
      (1 / 2 : ℝ) * realTrace E := by
    calc
      _ = realTrace (Research.QuantumChannel.krausMap K H) + realTrace ((1 / 2 : ℝ) • E) := by
        simp only [F, realTrace, Matrix.trace_add, Complex.add_re]
      _ = _ := by rw [realTrace_real_smul]
  have hHtr : realTrace H = traceNorm X := by
    rw [traceNorm, sqrt_gram_eq_hermitianAbs X hX]
  rw [hF] at hnorm
  rw [hHtr] at hPhi hE
  linarith

end Generator

noncomputable def diagonalDuplicate (A : Mat n) : Mat (n ⊕ n) :=
  Matrix.fromBlocks A 0 0 A

theorem diagonalDuplicate_posSemidef (A : Mat n) (hA : A.PosSemidef) :
    (diagonalDuplicate A).PosSemidef := blockDiagonal_posSemidef A A hA hA

omit [DecidableEq n] in
theorem diagonalDuplicate_mul (A B : Mat n) :
    diagonalDuplicate A * diagonalDuplicate B = diagonalDuplicate (A * B) := by
  simp only [diagonalDuplicate, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, zero_add, add_zero]

omit [Fintype n] [DecidableEq n] in
theorem diagonalDuplicate_star (A : Mat n) :
    (diagonalDuplicate A).conjTranspose = diagonalDuplicate A.conjTranspose := by
  simp only [diagonalDuplicate, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

omit [Fintype n] [DecidableEq n] in
theorem diagonalDuplicate_sub (A B : Mat n) :
    diagonalDuplicate (A - B) = diagonalDuplicate A - diagonalDuplicate B := by
  ext i j
  cases i <;> cases j <;> simp [diagonalDuplicate, Matrix.fromBlocks]

omit [Fintype n] [DecidableEq n] in
theorem diagonalDuplicate_real_smul (c : ℝ) (A : Mat n) :
    diagonalDuplicate (c • A) = c • diagonalDuplicate A := by
  ext i j
  cases i <;> cases j <;> simp [diagonalDuplicate, Matrix.fromBlocks]

omit [Fintype n] in
theorem diagonalDuplicate_one : diagonalDuplicate (1 : Mat n) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [diagonalDuplicate, Matrix.fromBlocks, Matrix.one_apply]

omit [Fintype n] [DecidableEq n] in
theorem diagonalDuplicate_sum {ι : Type*} [Fintype ι] (A : ι → Mat n) :
    diagonalDuplicate (∑ i, A i) = ∑ i, diagonalDuplicate (A i) := by
  ext i j
  cases i <;> cases j <;> simp [diagonalDuplicate, Matrix.fromBlocks, Matrix.sum_apply]

omit [Fintype n] [DecidableEq n] in
theorem hermitianDilation_sub (A B : Mat n) :
    hermitianDilation (A - B) = hermitianDilation A - hermitianDilation B := by
  ext i j
  cases i <;> cases j <;> simp [hermitianDilation, Matrix.fromBlocks, Matrix.conjTranspose_sub]

omit [Fintype n] [DecidableEq n] in
theorem hermitianDilation_real_smul (c : ℝ) (A : Mat n) :
    hermitianDilation (c • A) = c • hermitianDilation A := by
  ext i j
  cases i <;> cases j <;> simp [hermitianDilation, Matrix.fromBlocks, Matrix.conjTranspose_smul]

omit [Fintype n] [DecidableEq n] in
theorem hermitianDilation_sum {ι : Type*} [Fintype ι] (A : ι → Mat n) :
    hermitianDilation (∑ i, A i) = ∑ i, hermitianDilation (A i) := by
  ext i j
  cases i <;> cases j <;>
    simp [hermitianDilation, Matrix.fromBlocks, Matrix.sum_apply, Matrix.conjTranspose_sum]

omit [DecidableEq n] in
theorem hermitianDilation_sandwich (A X : Mat n) :
    diagonalDuplicate A * hermitianDilation X * (diagonalDuplicate A).conjTranspose =
      hermitianDilation (A * X * A.conjTranspose) := by
  simp only [diagonalDuplicate, hermitianDilation, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, add_zero, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem hermitianDilation_jordan (G X : Mat n) (hG : G.IsHermitian) :
    hermitianDilation (G * X + X * G) =
      diagonalDuplicate G * hermitianDilation X + hermitianDilation X * diagonalDuplicate G := by
  simp only [diagonalDuplicate, hermitianDilation, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, hG.eq]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks, add_comm]

section Dilation

variable {κ : Type*} [Fintype κ]

omit [DecidableEq n] in
theorem krausGram_duplicate (K : κ → Mat n) :
    krausGram (fun j => diagonalDuplicate (K j)) = diagonalDuplicate (krausGram K) := by
  simp only [krausGram, diagonalDuplicate_star, diagonalDuplicate_mul, diagonalDuplicate_sum]

omit [DecidableEq n] in
theorem krausMap_dilation (K : κ → Mat n) (X : Mat n) :
    Research.QuantumChannel.krausMap (fun j => diagonalDuplicate (K j)) (hermitianDilation X) =
      hermitianDilation (Research.QuantumChannel.krausMap K X) := by
  simp only [Research.QuantumChannel.krausMap, hermitianDilation_sandwich, hermitianDilation_sum]

omit [DecidableEq n] in
theorem dissipator_dilation (K : κ → Mat n) (X : Mat n) :
    dissipator (fun j => diagonalDuplicate (K j)) (hermitianDilation X) =
      hermitianDilation (dissipator K X) := by
  simp only [dissipator, krausMap_dilation, krausGram_duplicate, hermitianDilation_sub,
    hermitianDilation_real_smul, hermitianDilation_jordan _ X (krausGram_posSemidef K).isHermitian]

/-- Full complex-input estimate. The Hermitian dilation contributes exactly
the same factor two on both sides, so the constant is unchanged. -/
theorem dissipator_traceNorm_bound (K : κ → Mat n) (X : Mat n) (c : ℝ) (hc : 0 < c)
    (hbound : (c • (1 : Mat n) - krausGram K).PosSemidef) :
    traceNorm (dissipator K X) ≤ 2 * c * traceNorm X := by
  have hb : (c • (1 : Mat (n ⊕ n)) -
      krausGram (fun j => diagonalDuplicate (K j))).PosSemidef := by
    rw [krausGram_duplicate, ← diagonalDuplicate_one, ← diagonalDuplicate_real_smul,
      ← diagonalDuplicate_sub]
    exact diagonalDuplicate_posSemidef _ hbound
  have h := dissipator_traceNorm_bound_hermitian (fun j => diagonalDuplicate (K j))
    (hermitianDilation X) (hermitianDilation_isHermitian X) c hc hb
  rw [dissipator_dilation, traceNorm_hermitianDilation, traceNorm_hermitianDilation] at h
  linarith

end Dilation

section Amplification

variable {κ R : Type*} [Fintype κ] [Fintype R] [DecidableEq R]

noncomputable def amplify (A : Mat n) : Mat (R × n) := (1 : Mat R) ⊗ₖ A

theorem amplify_posSemidef (A : Mat n) (hA : A.PosSemidef) :
    (amplify (R := R) A).PosSemidef := by
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Mat R) ⊗ₖ Y)
  simpa only [amplify, hY, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul] using h

omit [Fintype n] [Fintype R] in
theorem amplify_scalar_sub (c : ℝ) (G : Mat n) :
    amplify (R := R) (c • (1 : Mat n) - G) = c • (1 : Mat (R × n)) - amplify G := by
  ext i j
  simp only [amplify, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff, Complex.real_smul]

omit [DecidableEq n] in
theorem krausGram_amplify (K : κ → Mat n) :
    krausGram (fun j => amplify (R := R) (K j)) = amplify (krausGram K) := by
  simp only [krausGram, amplify, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]

theorem dissipator_traceNorm_bound_nonneg (K : κ → Mat n) (X : Mat n) (c : ℝ) (hc : 0 ≤ c)
    (hbound : (c • (1 : Mat n) - krausGram K).PosSemidef) :
    traceNorm (dissipator K X) ≤ 2 * c * traceNorm X := by
  by_cases hc0 : c = 0
  · subst c
    have hle : krausGram K ≤ 0 := by simpa using hbound.nonneg
    have hG0 : krausGram K = 0 := le_antisymm hle (krausGram_posSemidef K).nonneg
    have hz : ∀ j, K j = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => (Matrix.posSemidef_conjTranspose_mul_self (K j)).nonneg)).mp hG0
      intro j
      exact Matrix.conjTranspose_mul_self_eq_zero.mp (h j (Finset.mem_univ j))
    simp [dissipator, Research.QuantumChannel.krausMap, krausGram, hz]
  · exact dissipator_traceNorm_bound K X c (lt_of_le_of_ne hc (Ne.symm hc0)) hbound

/-- Uniform over every finite quantum ancilla and every complex input matrix. -/
theorem amplified_dissipator_traceNorm_bound (K : κ → Mat n) (X : Mat (R × n)) :
    traceNorm (dissipator (fun j => amplify (R := R) (K j)) X) ≤
      2 * realTrace (krausGram K) * traceNorm X := by
  have hc : 0 ≤ realTrace (krausGram K) :=
    (Complex.nonneg_iff.mp (krausGram_posSemidef K).trace_nonneg).1
  apply dissipator_traceNorm_bound_nonneg _ X _ hc
  rw [krausGram_amplify, ← amplify_scalar_sub]
  exact amplify_posSemidef _ (trace_domination (krausGram_posSemidef K))

noncomputable def ancillaBlock (X : Mat (R × n)) (i j : R) : Mat n :=
  fun a b => X (i, a) (j, b)

omit [DecidableEq n] in
theorem ancillaBlock_mul_left (G : Mat n) (X : Mat (R × n)) (i j : R) :
    ancillaBlock (amplify G * X) i j = G * ancillaBlock X i j := by
  ext a b
  simp [ancillaBlock, amplify, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]

omit [DecidableEq n] in
theorem ancillaBlock_mul_right (G : Mat n) (X : Mat (R × n)) (i j : R) :
    ancillaBlock (X * amplify G) i j = ancillaBlock X i j * G := by
  ext a b
  simp [ancillaBlock, amplify, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite]

omit [DecidableEq n] in
theorem ancillaBlock_krausMap (K : κ → Mat n) (X : Mat (R × n)) (i j : R) :
    ancillaBlock (Research.QuantumChannel.krausMap (fun h => amplify (R := R) (K h)) X) i j =
      Research.QuantumChannel.krausMap K (ancillaBlock X i j) := by
  have hs (h : κ) : (amplify (R := R) (K h)).conjTranspose = amplify (K h).conjTranspose := by
    simp [amplify, Matrix.conjTranspose_kronecker]
  ext a b
  simp only [Research.QuantumChannel.krausMap, ancillaBlock, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro h _
  change ancillaBlock (amplify (K h) * X * (amplify (K h)).conjTranspose) i j a b = _
  rw [hs, ancillaBlock_mul_right, ancillaBlock_mul_left]

end Amplification

section PositiveKrausChannel

variable {κ R : Type*} [Fintype κ] [Fintype R] [DecidableEq R] {d : ℕ}

theorem centered_krausGram (B : κ → Mat (Fin d))
    (hB : ∀ h, (B h).conjTranspose = B h) :
    krausGram (fun h => Research.KrausAlgebra.centered (B h)) = Research.KrausAlgebra.gram B := by
  simp only [krausGram, Research.KrausAlgebra.gram,
    Research.KrausAlgebra.centered_conjTranspose _ (hB _), pow_two]

theorem amplified_centered_channel_identity (B : κ → Mat (Fin d))
    (hB : ∀ h, (B h).conjTranspose = B h) (hcomplete : ∑ h, B h ^ 2 = 1)
    (X : Mat (R × Fin d)) :
    Research.QuantumChannel.krausMap (fun h => amplify (R := R) (B h)) X - X =
      dissipator (fun h => amplify (R := R) (Research.KrausAlgebra.centered (B h))) X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change
    (ancillaBlock (Research.QuantumChannel.krausMap (fun h => amplify (R := R) (B h)) X) i j -
      ancillaBlock X i j) a b =
    (ancillaBlock (Research.QuantumChannel.krausMap
      (fun h => amplify (R := R) (Research.KrausAlgebra.centered (B h))) X) i j -
      (1 / 2 : ℝ) •
        (ancillaBlock (krausGram (fun h => amplify (R := R) (Research.KrausAlgebra.centered (B h))) * X) i j +
          ancillaBlock (X * krausGram (fun h => amplify (R := R) (Research.KrausAlgebra.centered (B h)))) i j)) a b
  simp only [ancillaBlock_krausMap, krausGram_amplify, centered_krausGram B hB,
    ancillaBlock_mul_left, ancillaBlock_mul_right]
  have h := congrFun (congrFun
    (Research.QuantumChannel.centered_channel_identity B hB hcomplete (ancillaBlock X i j)) a) b
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h

theorem centered_trace_budget (hd : 0 < d) (B : κ → Mat (Fin d))
    (hB : ∀ h, (B h).conjTranspose = B h) (hcomplete : ∑ h, B h ^ 2 = 1) :
    realTrace (Research.KrausAlgebra.gram B) =
      (d : ℝ) * (1 - (Research.QuantumChannel.entanglementFidelity B).re) := by
  have h := congrArg Complex.re
    (Research.QuantumChannel.centered_gram_trace_fidelity hd B hB hcomplete)
  simpa [realTrace, Complex.mul_re] using h

/-- The manuscript's linear diamond estimate in its equivalent defining
form: the same bound holds for every finite ancilla and arbitrary complex X.
There is no Hermitian restriction or dimension cost from the ancilla. -/
theorem positive_kraus_uniform_traceNorm_bound (hd : 0 < d) (B : κ → Mat (Fin d))
    (hB : ∀ h, (B h).PosSemidef) (hcomplete : ∑ h, B h ^ 2 = 1)
    (X : Mat (R × Fin d)) :
    traceNorm (Research.QuantumChannel.krausMap (fun h => amplify (R := R) (B h)) X - X) ≤
      2 * (d : ℝ) * (1 - (Research.QuantumChannel.entanglementFidelity B).re) * traceNorm X := by
  have hh (h : κ) : (B h).conjTranspose = B h := (hB h).isHermitian.eq
  rw [amplified_centered_channel_identity B hh hcomplete]
  have h := amplified_dissipator_traceNorm_bound
    (fun h => Research.KrausAlgebra.centered (B h)) X
  rw [centered_krausGram B hh, centered_trace_budget hd B hh hcomplete] at h
  simpa only [mul_assoc] using h

theorem positive_kraus_diamond_bound (hd : 0 < d) (B : κ → Mat (Fin d))
    (hB : ∀ h, (B h).PosSemidef) (hcomplete : ∑ h, B h ^ 2 = 1)
    (a : ℕ) (X : Mat (Fin a × Fin d)) :
    traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤
      2 * (d : ℝ) * (1 - (Research.QuantumChannel.entanglementFidelity B).re) * traceNorm X :=
  positive_kraus_uniform_traceNorm_bound hd B hB hcomplete X

end PositiveKrausChannel

section ActualRecovery

variable {κ Q : Type*} [Fintype κ] [Fintype Q] [DecidableEq Q] {d : ℕ}

/-- Full amplified recovery guarantee for the explicit physical decoder,
with the true Born-record reference deviation on the right-hand side. -/
theorem physical_decoded_diamond_bound (hd : 0 < d)
    (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (hA : ∑ h, (A h).conjTranspose * A h = 1)
    (a : ℕ) (X : Mat (Fin a × Fin d)) :
    traceNorm (Research.QuantumChannel.amplifiedMap a (correctedKraus A i₀) X - X) ≤
      2 * (d : ℝ) *
        (∑ h, Research.BornConservation.bornWeight
          (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)) *
            traceNorm (Research.BornConservation.normalizedReference
              (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)) -
                (d : ℝ)⁻¹ • (1 : Mat (Fin d)))) * traceNorm X := by
  have hK : ∀ j, (correctedKraus A i₀ j).PosSemidef := by
    rintro ⟨h, j⟩
    unfold correctedKraus
    rw [decoderKraus_correct]
    cases j with
    | none => exact Research.QuantumRecoveryMatrix.positiveKraus_posSemidef _
    | some j => exact Matrix.PosSemidef.zero
  have hKcomplete : ∑ j, correctedKraus A i₀ j ^ 2 = 1 := by
    have h := correctedKraus_complete A i₀ hA
    simpa only [(hK _).isHermitian.eq, ← pow_two] using h
  have hn := positive_kraus_diamond_bound hd (correctedKraus A i₀) hK hKcomplete a X
  have hf := physical_decoded_infidelity_bound hd A i₀ hA
  exact hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by positivity)) (traceNorm_nonneg X))

end ActualRecovery

end Research.QuantumDiamond
