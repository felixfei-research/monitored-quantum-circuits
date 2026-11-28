import Research.QuantumRecoveryMatrix
import Mathlib.Data.Matrix.Basis

/-!
# A rank-deficient branchwise polar decoder

The decoder is an explicit finite Kraus family. Its first Kraus operator is
formed from the spectral reciprocal of sqrt(A†A), with reciprocal zero at
zero. Reset Kraus operators on the unused output subspace complete it to a
trace-preserving completely positive map. No full-rank or polar-extension
hypothesis is used.
-/

namespace Research.QuantumPolarDecoder

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Kronecker Research.QuantumCutCore Research.QuantumRecoveryMatrix

section SpectralReciprocal

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def spectralMatrix (U : Matrix.unitaryGroup n ℂ) (f : n → ℝ) : Mat n :=
  U.val * Matrix.diagonal (fun i => (f i : ℂ)) * U.val.conjTranspose

private theorem unitaryConjugate_mul (U : Matrix.unitaryGroup n ℂ) (X Y : Mat n) :
    (U.val * X * U.val.conjTranspose) * (U.val * Y * U.val.conjTranspose) =
      U.val * (X * Y) * U.val.conjTranspose := by
  have hU : U.val.conjTranspose * U.val = 1 := U.prop.1
  calc
    _ = U.val * (X * (U.val.conjTranspose * U.val) * Y) * U.val.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one]

theorem spectralMatrix_mul (U : Matrix.unitaryGroup n ℂ) (f g : n → ℝ) :
    spectralMatrix U f * spectralMatrix U g = spectralMatrix U (fun i => f i * g i) := by
  unfold spectralMatrix
  rw [unitaryConjugate_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  congr 1
  funext i
  exact (Complex.ofReal_mul _ _).symm

theorem spectralMatrix_isHermitian (U : Matrix.unitaryGroup n ℂ) (f : n → ℝ) :
    (spectralMatrix U f).IsHermitian := by
  apply Matrix.isHermitian_mul_mul_conjTranspose
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  simp [IsSelfAdjoint]

noncomputable def spectralInverse (B : Mat n) (hB : B.IsHermitian) : Mat n :=
  spectralMatrix hB.eigenvectorUnitary (fun i => (hB.eigenvalues i)⁻¹)

theorem spectralInverse_isHermitian (B : Mat n) (hB : B.IsHermitian) :
    (spectralInverse B hB).IsHermitian := spectralMatrix_isHermitian _ _

theorem spectralInverse_mul_sq (B : Mat n) (hB : B.IsHermitian) :
    spectralInverse B hB * B ^ 2 = B := by
  let U := hB.eigenvectorUnitary
  let f := hB.eigenvalues
  have hs : B = spectralMatrix U f := hB.spectral_theorem
  change spectralMatrix U (fun i => (f i)⁻¹) * B ^ 2 = B
  calc
    _ = spectralMatrix U (fun i => (f i)⁻¹) * (spectralMatrix U f) ^ 2 :=
      congrArg (fun Z => spectralMatrix U (fun i => (f i)⁻¹) * Z ^ 2) hs
    _ = spectralMatrix U f := by
      rw [pow_two, spectralMatrix_mul, spectralMatrix_mul]
      congr 1
      funext i
      by_cases hi : f i = 0
      · simp [hi]
      · field_simp
    _ = B := hs.symm

theorem spectralInverse_sq_sandwich (B : Mat n) (hB : B.IsHermitian) :
    (spectralInverse B hB) ^ 2 * B ^ 2 * (spectralInverse B hB) ^ 2 =
      (spectralInverse B hB) ^ 2 := by
  let U := hB.eigenvectorUnitary
  let f := hB.eigenvalues
  have hs : B = spectralMatrix U f := hB.spectral_theorem
  change (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2 * B ^ 2 *
      (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2 = _
  calc
    _ = (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2 * (spectralMatrix U f) ^ 2 *
        (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2 :=
      congrArg (fun Z => (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2 * Z ^ 2 *
        (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2) hs
    _ = (spectralMatrix U (fun i => (f i)⁻¹)) ^ 2 := by
      simp only [pow_two, spectralMatrix_mul]
      congr 1
      funext i
      by_cases hi : f i = 0
      · simp [hi]
      · field_simp

end SpectralReciprocal

section Polar

variable {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

noncomputable def gramReciprocal (A : Matrix Q (Fin d) ℂ) : Mat (Fin d) :=
  spectralInverse (positiveKraus A) (positiveKraus_posSemidef A).isHermitian

noncomputable def polarPartial (A : Matrix Q (Fin d) ℂ) : Matrix (Fin d) Q ℂ :=
  gramReciprocal A * A.conjTranspose

noncomputable def polarSupport (A : Matrix Q (Fin d) ℂ) : Mat Q :=
  (polarPartial A).conjTranspose * polarPartial A

noncomputable def polarComplement (A : Matrix Q (Fin d) ℂ) : Mat Q :=
  1 - polarSupport A

omit [DecidableEq Q] in
theorem gramReciprocal_isHermitian (A : Matrix Q (Fin d) ℂ) :
    (gramReciprocal A).IsHermitian := spectralInverse_isHermitian _ _

omit [DecidableEq Q] in
theorem polarPartial_correct (A : Matrix Q (Fin d) ℂ) :
    polarPartial A * A = positiveKraus A := by
  rw [polarPartial, Matrix.mul_assoc, ← positiveKraus_sq]
  exact spectralInverse_mul_sq _ _

omit [DecidableEq Q] in
theorem polarSupport_isHermitian (A : Matrix Q (Fin d) ℂ) :
    (polarSupport A).IsHermitian := Matrix.isHermitian_transpose_mul_self _

omit [DecidableEq Q] in
theorem polarSupport_eq (A : Matrix Q (Fin d) ℂ) :
    polarSupport A = A * (gramReciprocal A) ^ 2 * A.conjTranspose := by
  simp only [polarSupport, polarPartial, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (gramReciprocal_isHermitian A).eq,
    pow_two, Matrix.mul_assoc]

omit [DecidableEq Q] in
theorem polarSupport_idempotent (A : Matrix Q (Fin d) ℂ) :
    polarSupport A * polarSupport A = polarSupport A := by
  rw [polarSupport_eq]
  calc
    _ = A * ((gramReciprocal A) ^ 2 * (A.conjTranspose * A) * (gramReciprocal A) ^ 2) *
        A.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = A * (gramReciprocal A) ^ 2 * A.conjTranspose := by
      rw [← positiveKraus_sq]
      congr 2
      exact spectralInverse_sq_sandwich _ _

theorem polarComplement_isHermitian (A : Matrix Q (Fin d) ℂ) :
    (polarComplement A).IsHermitian := Matrix.isHermitian_one.sub (polarSupport_isHermitian A)

theorem polarComplement_idempotent (A : Matrix Q (Fin d) ℂ) :
    polarComplement A * polarComplement A = polarComplement A := by
  unfold polarComplement
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, polarSupport_idempotent]
  abel

theorem polarComplement_posSemidef (A : Matrix Q (Fin d) ℂ) :
    (polarComplement A).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (polarComplement A)
  simpa only [(polarComplement_isHermitian A).eq, polarComplement_idempotent] using h

theorem polarComplement_annihilates (A : Matrix Q (Fin d) ℂ) :
    polarComplement A * A = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  calc
    _ = A.conjTranspose *
        ((polarComplement A).conjTranspose * polarComplement A) * A := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A.conjTranspose * polarComplement A * A := by
      rw [(polarComplement_isHermitian A).eq, polarComplement_idempotent]
    _ = A.conjTranspose * A - A.conjTranspose * polarSupport A * A := by
      simp only [polarComplement, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    _ = A.conjTranspose * A - (polarPartial A * A).conjTranspose * (polarPartial A * A) := by
      simp only [polarSupport, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 0 := by
      rw [polarPartial_correct, (positiveKraus_posSemidef A).isHermitian.eq,
        ← pow_two, positiveKraus_sq, sub_self]

noncomputable def resetKraus (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (j : Q) :
    Matrix (Fin d) Q ℂ := Matrix.single i₀ j (1 : ℂ) * polarComplement A

theorem resetKraus_annihilates (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (j : Q) :
    resetKraus A i₀ j * A = 0 := by
  rw [resetKraus, Matrix.mul_assoc, polarComplement_annihilates, Matrix.mul_zero]

private theorem resetBasis_complete (i₀ : Fin d) :
    (∑ j : Q, (Matrix.single i₀ j (1 : ℂ)).conjTranspose * Matrix.single i₀ j (1 : ℂ)) =
      (1 : Mat Q) := by
  simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  ext a b
  simp only [Matrix.sum_apply, Matrix.single, Matrix.one_apply]
  simp [ite_and, eq_comm]

theorem resetKraus_complete (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    (∑ j, (resetKraus A i₀ j).conjTranspose * resetKraus A i₀ j) = polarComplement A := by
  calc
    _ = (polarComplement A).conjTranspose *
        (∑ j : Q, (Matrix.single i₀ j (1 : ℂ)).conjTranspose * Matrix.single i₀ j (1 : ℂ)) *
          polarComplement A := by
      simp only [resetKraus, Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul,
        Matrix.mul_assoc]
    _ = polarComplement A := by
      rw [resetBasis_complete, mul_one, (polarComplement_isHermitian A).eq,
        polarComplement_idempotent]

noncomputable def decoderKraus (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    Option Q → Matrix (Fin d) Q ℂ
  | none => polarPartial A
  | some j => resetKraus A i₀ j

/-- Exact completeness of the branchwise decoder, valid even for rank-zero A. -/
theorem decoderKraus_complete (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    (∑ j, (decoderKraus A i₀ j).conjTranspose * decoderKraus A i₀ j) = 1 := by
  rw [Fintype.sum_option]
  change polarSupport A + (∑ j, (resetKraus A i₀ j).conjTranspose * resetKraus A i₀ j) = 1
  rw [resetKraus_complete, polarComplement]
  abel

end Polar

section RectangularChannels

variable {κ M N : Type*} [Fintype κ] [Fintype M] [Fintype N]

noncomputable def rectangularKrausMap (K : κ → Matrix N M ℂ) (X : Mat M) : Mat N :=
  ∑ j, K j * X * (K j).conjTranspose

omit [Fintype N] in
theorem rectangularKrausMap_add (K : κ → Matrix N M ℂ) (X Y : Mat M) :
    rectangularKrausMap K (X + Y) = rectangularKrausMap K X + rectangularKrausMap K Y := by
  simp only [rectangularKrausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

omit [Fintype N] in
theorem rectangularKrausMap_smul (K : κ → Matrix N M ℂ) (c : ℂ) (X : Mat M) :
    rectangularKrausMap K (c • X) = c • rectangularKrausMap K X := by
  simp only [rectangularKrausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem rectangularKrausMap_posSemidef (K : κ → Matrix N M ℂ)
    (X : Mat M) (hX : X.PosSemidef) : (rectangularKrausMap K X).PosSemidef :=
  Research.QuantumChannel.posSemidef_sum Finset.univ _
    (fun j _ => hX.mul_mul_conjTranspose_same (K j))

theorem rectangularKrausMap_trace [DecidableEq M] (K : κ → Matrix N M ℂ)
    (hK : ∑ j, (K j).conjTranspose * K j = 1) (X : Mat M) :
    Matrix.trace (rectangularKrausMap K X) = Matrix.trace X := by
  unfold rectangularKrausMap
  rw [Matrix.trace_sum]
  calc
    (∑ j, Matrix.trace (K j * X * (K j).conjTranspose)) =
        ∑ j, Matrix.trace (X * ((K j).conjTranspose * K j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace (X * ∑ j, (K j).conjTranspose * K j) := by
      simp only [Matrix.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace X := by rw [hK, Matrix.mul_one]

noncomputable def rectangularAmplification (k : ℕ) (K : κ → Matrix N M ℂ)
    (X : Mat (Fin k × M)) : Mat (Fin k × N) :=
  rectangularKrausMap (fun j => (1 : Mat (Fin k)) ⊗ₖ K j) X

/-- Positivity on every ancilla, including entangled inputs. -/
theorem rectangularAmplification_posSemidef (k : ℕ) (K : κ → Matrix N M ℂ)
    (X : Mat (Fin k × M)) (hX : X.PosSemidef) :
    (rectangularAmplification k K X).PosSemidef :=
  rectangularKrausMap_posSemidef _ X hX

omit [Fintype N] in
/-- Identifies the amplified Kraus family with identity tensor the original map. -/
theorem rectangularAmplification_on_kronecker (k : ℕ) (K : κ → Matrix N M ℂ)
    (Y : Mat (Fin k)) (X : Mat M) :
    rectangularAmplification k K (Y ⊗ₖ X) = Y ⊗ₖ rectangularKrausMap K X := by
  simp only [rectangularAmplification, rectangularKrausMap, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]

end RectangularChannels

section Decoder

variable {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

noncomputable def decoderMap (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (X : Mat Q) :
    Mat (Fin d) := rectangularKrausMap (decoderKraus A i₀) X

/-- The adjoint of the constructed partial decoder is the actual polar
factor: W sqrt(A†A)=A, including the null space. -/
theorem polar_factorization (A : Matrix Q (Fin d) ℂ) :
    (polarPartial A).conjTranspose * positiveKraus A = A := by
  rw [← polarPartial_correct A, ← Matrix.mul_assoc]
  change polarSupport A * A = A
  have h := polarComplement_annihilates A
  have hz : A - polarSupport A * A = 0 := by
    simpa only [polarComplement, Matrix.sub_mul, Matrix.one_mul] using h
  exact (sub_eq_zero.mp hz).symm

theorem resetKraus_map (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (X : Mat Q) :
    (∑ j, resetKraus A i₀ j * X * (resetKraus A i₀ j).conjTranspose) =
      Matrix.single i₀ i₀ (Matrix.trace (polarComplement A * X)) := by
  have hterm (j : Q) : resetKraus A i₀ j * X * (resetKraus A i₀ j).conjTranspose =
      Matrix.single i₀ i₀ ((polarComplement A * X * (polarComplement A).conjTranspose) j j) := by
    calc
      _ = Matrix.single i₀ j (1 : ℂ) *
          (polarComplement A * X * (polarComplement A).conjTranspose) *
            Matrix.single j i₀ (1 : ℂ) := by
        simp only [resetKraus, Matrix.conjTranspose_mul, Matrix.conjTranspose_single,
          star_one, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  simp_rw [hterm]
  have hsum : (∑ j : Q, Matrix.single i₀ i₀
      ((polarComplement A * X * (polarComplement A).conjTranspose) j j)) =
      Matrix.single i₀ i₀ (Matrix.trace
        (polarComplement A * X * (polarComplement A).conjTranspose)) := by
    ext i k
    simp [Matrix.sum_apply, Matrix.single, Matrix.trace, ite_and]
  rw [hsum, Matrix.trace_mul_cycle, (polarComplement_isHermitian A).eq,
    polarComplement_idempotent]

/-- Exactly the manuscript's polar decoder formula:
D X D† + Tr[(I−D†D)X] |0><0|. -/
theorem decoderMap_eq_polar_formula (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (X : Mat Q) :
    decoderMap A i₀ X = polarPartial A * X * (polarPartial A).conjTranspose +
      Matrix.single i₀ i₀ (Matrix.trace (polarComplement A * X)) := by
  unfold decoderMap rectangularKrausMap
  rw [Fintype.sum_option]
  change polarPartial A * X * (polarPartial A).conjTranspose +
    (∑ j, resetKraus A i₀ j * X * (resetKraus A i₀ j).conjTranspose) = _
  rw [resetKraus_map]

/-- Trace preservation holds for every complex input, including all states
outside the physical branch's support. -/
theorem decoderMap_trace (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (X : Mat Q) :
    Matrix.trace (decoderMap A i₀ X) = Matrix.trace X :=
  rectangularKrausMap_trace _ (decoderKraus_complete A i₀) X

/-- Complete positivity of the actual branchwise decoder. -/
theorem decoderMap_completely_positive (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (k : ℕ) (X : Mat (Fin k × Q)) (hX : X.PosSemidef) :
    (rectangularAmplification k (decoderKraus A i₀) X).PosSemidef :=
  rectangularAmplification_posSemidef _ _ X hX

/-- Each correction Kraus operator acts as the positive Gram root or zero
on the branch, including every rank-deficient and zero-probability case. -/
theorem decoderKraus_correct (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d) (j : Option Q) :
    decoderKraus A i₀ j * A = match j with
      | none => positiveKraus A
      | some _ => 0 := by
  cases j with
  | none => exact polarPartial_correct A
  | some j => exact resetKraus_annihilates A i₀ j

/-- The actual CPTP decoder transforms the physical branch into precisely
the positive-Kraus sandwich used by the matrix recovery-overlap proof. -/
theorem decoderMap_corrected_branch (A : Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (X : Mat (Fin d)) :
    decoderMap A i₀ (A * X * A.conjTranspose) = positiveKraus A * X * positiveKraus A := by
  have hcomp (E : Matrix (Fin d) Q ℂ) :
      E * (A * X * A.conjTranspose) * E.conjTranspose =
        (E * A) * X * (E * A).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  unfold decoderMap rectangularKrausMap
  simp_rw [hcomp]
  rw [Fintype.sum_option]
  simp only [decoderKraus_correct, (positiveKraus_posSemidef A).isHermitian.eq,
    Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Finset.sum_const_zero, add_zero]

/-- Existence is unconditional apart from the physical positive code dimension. -/
theorem exists_cptp_polar_decoder (hd : 0 < d) (A : Matrix Q (Fin d) ℂ) :
    ∃ K : Option Q → Matrix (Fin d) Q ℂ,
      (∑ j, (K j).conjTranspose * K j) = 1 ∧
      (∀ k (X : Mat (Fin k × Q)), X.PosSemidef →
        (rectangularAmplification k K X).PosSemidef) ∧
      (∀ X : Mat (Fin d), rectangularKrausMap K (A * X * A.conjTranspose) =
        positiveKraus A * X * positiveKraus A) := by
  refine ⟨decoderKraus A ⟨0, hd⟩, decoderKraus_complete A ⟨0, hd⟩, ?_, ?_⟩
  · intro k X hX
    exact decoderMap_completely_positive A ⟨0, hd⟩ k X hX
  · intro X
    exact decoderMap_corrected_branch A ⟨0, hd⟩ X

end Decoder

section PhysicalInstrument

variable {κ Q : Type*} [Fintype κ] [Fintype Q] [DecidableEq Q] {d : ℕ}

/-- The physical instrument followed by its record-dependent decoder,
with every original and recovery record retained as a Kraus label. -/
noncomputable def correctedKraus (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    κ × Option Q → Mat (Fin d) :=
  fun j => decoderKraus (A j.1) i₀ j.2 * A j.1

theorem correctedKraus_complete (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (hA : ∑ h, (A h).conjTranspose * A h = 1) :
    (∑ j, (correctedKraus A i₀ j).conjTranspose * correctedKraus A i₀ j) = 1 := by
  have hstar (h : κ) : (positiveKraus (A h)).conjTranspose = positiveKraus (A h) :=
    (positiveKraus_posSemidef (A h)).isHermitian.eq
  have hgram (h : κ) : (positiveKraus (A h)).conjTranspose * positiveKraus (A h) =
      (A h).conjTranspose * A h := by
    rw [hstar, ← pow_two, positiveKraus_sq]
  simp only [correctedKraus, Fintype.sum_prod_type, Fintype.sum_option,
    decoderKraus_correct, hgram, Matrix.conjTranspose_zero, Matrix.zero_mul,
    Finset.sum_const_zero, add_zero]
  exact hA

theorem correctedKraus_channel_eq (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (X : Mat (Fin d)) :
    Research.QuantumChannel.krausMap (correctedKraus A i₀) X =
      Research.QuantumChannel.krausMap (fun h => positiveKraus (A h)) X := by
  simp only [Research.QuantumChannel.krausMap, correctedKraus, Fintype.sum_prod_type,
    Fintype.sum_option, decoderKraus_correct, Matrix.conjTranspose_zero,
    Matrix.zero_mul, Finset.sum_const_zero, add_zero]

/-- The actual Bell fidelity of the decoded physical channel, with its full
Kraus record, is exactly the fidelity of the positive-Gram family. -/
theorem correctedKraus_entanglementFidelity (hd : 0 < d)
    (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    Research.QuantumChannel.entanglementFidelity (correctedKraus A i₀) =
      Research.QuantumChannel.entanglementFidelity (fun h => positiveKraus (A h)) := by
  rw [Research.QuantumChannel.entanglementFidelity_trace_formula hd,
    Research.QuantumChannel.entanglementFidelity_trace_formula hd]
  simp only [correctedKraus, Fintype.sum_prod_type, Fintype.sum_option,
    decoderKraus_correct, Matrix.trace_zero, Complex.normSq_zero,
    zero_div, Finset.sum_const_zero, add_zero]

/-- Recovery guarantee for an explicit record-dependent CPTP decoder, against
the original physical Born distribution and normalized reference state. -/
theorem physical_decoded_infidelity_bound (hd : 0 < d)
    (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (hA : ∑ h, (A h).conjTranspose * A h = 1) :
    1 - (Research.QuantumChannel.entanglementFidelity (correctedKraus A i₀)).re ≤
      ∑ h, Research.BornConservation.bornWeight
        (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)) *
          traceNorm (Research.BornConservation.normalizedReference
            (Research.BornConservation.branch (Research.EncodedInput.bellCoefficient d) (A h)) -
              (d : ℝ)⁻¹ • (1 : Mat (Fin d))) := by
  rw [correctedKraus_entanglementFidelity hd]
  exact physical_positiveKraus_infidelity_bound hd A hA

end PhysicalInstrument

end Research.QuantumPolarDecoder
