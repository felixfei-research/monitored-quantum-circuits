import Research.QuantumChannel
import Research.BornConservation

/-!
# Isometric encoding of the actual normalized Bell input

The coefficient matrix is obtained from `QuantumChannel.bellVector`, rather
than stipulated to have a normalized reference marginal. An isometry on its
second factor preserves both normalization and the maximally mixed reference.

Source: monitored-circuit manuscript, module 09_encoding_recovery.tex,
equation sc:encoder. The construction of the Haar compression family and its
distributional equivalence is outside this module.
-/

namespace Research.EncodedInput

open scoped BigOperators Matrix
open BornConservation QuantumChannel

/-- The exact coefficient matrix of the normalized Bell vector defined in
`QuantumChannel`, in the same reference/system basis convention. -/
noncomputable def bellCoefficient (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => bellVector d (i, j)

/-- Apply an encoder to the system half of the Bell coefficient matrix. -/
noncomputable def encodedInput {d : ℕ} {Q : Type*}
    (E : Matrix Q (Fin d) ℂ) : Matrix (Fin d) Q ℂ :=
  branch (bellCoefficient d) E

theorem bellCoefficient_eq_smul_one (d : ℕ) :
    bellCoefficient d = (Real.sqrt (d : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  by_cases h : i = j <;>
    simp [bellCoefficient, bellVector, h, smul_eq_mul]

/-- The Bell reference marginal is exactly the maximally mixed matrix. -/
theorem bellCoefficient_reference (d : ℕ) :
    reference (bellCoefficient d) = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [reference, bellCoefficient_eq_smul_one]
  have hs : (Real.sqrt (d : ℝ) : ℂ)⁻¹ * (Real.sqrt (d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, sqrt_dimension_sq]
  simp [smul_smul, hs]

/-- Positive logical dimension gives unit Born weight for the actual Bell
coefficient matrix. -/
theorem bellCoefficient_bornWeight {d : ℕ} (hd : 0 < d) :
    bornWeight (bellCoefficient d) = 1 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  apply Complex.ofReal_injective
  rw [← trace_reference, bellCoefficient_reference]
  simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hdC]

/-- An isometric encoder preserves the Bell reference marginal, including its
exact `1/d` normalization. -/
theorem encodedInput_reference {d : ℕ} {Q : Type*} [Fintype Q]
    (E : Matrix Q (Fin d) ℂ) (hE : Eᴴ * E = 1) :
    reference (encodedInput E) = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [encodedInput, reference_branch, hE, Matrix.transpose_one, Matrix.mul_one]
  exact bellCoefficient_reference d

/-- Every genuine isometric Bell encoder produces a normalized input for the
recursive Born-instrument tree. -/
theorem encodedInput_bornWeight {d : ℕ} {Q : Type*} [Fintype Q]
    (hd : 0 < d) (E : Matrix Q (Fin d) ℂ) (hE : Eᴴ * E = 1) :
    bornWeight (encodedInput E) = 1 := by
  have href : reference (encodedInput E) = reference (bellCoefficient d) :=
    (encodedInput_reference E hE).trans (bellCoefficient_reference d).symm
  have hw : bornWeight (encodedInput E) = bornWeight (bellCoefficient d) := by
    apply Complex.ofReal_injective
    simpa only [trace_reference] using congrArg Matrix.trace href
  rw [hw, bellCoefficient_bornWeight hd]

/-- The normalized reference of an isometrically encoded Bell input is `I/d`.
No normalization hypothesis on the resulting state is assumed. -/
theorem encodedInput_normalizedReference {d : ℕ} {Q : Type*} [Fintype Q]
    (hd : 0 < d) (E : Matrix Q (Fin d) ℂ) (hE : Eᴴ * E = 1) :
    normalizedReference (encodedInput E) =
      (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp [normalizedReference, encodedInput_bornWeight hd E hE, encodedInput_reference E hE]

end Research.EncodedInput
