import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Centered Kraus algebra for genuine finite complex matrices

This formalizes the algebraic identities in the proof of the monitored
circuit manuscript's linear diamond bound. Matrix multiplication is
noncommutative throughout; no commutation of a Kraus matrix with the
input matrix is assumed.

The identities themselves only need `sum B_h^2 = I`. The physical paper
uses positive Kraus operators, which additionally identify the sandwich
map with a completely positive channel and the coefficient sum of
squares with entanglement fidelity. Those interpretations and all
diamond-norm estimates are outside this file.
-/

namespace Research.KrausAlgebra

open scoped BigOperators

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

noncomputable def coefficient {d : ℕ} (B : Mat d) : ℂ :=
  Matrix.trace B / (d : ℂ)

noncomputable def centered {d : ℕ} (B : Mat d) : Mat d :=
  B - coefficient B • (1 : Mat d)

noncomputable def gram {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) : Mat d := ∑ h, (centered (B h)) ^ 2

noncomputable def coefficientSquares {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) : ℂ := ∑ h, coefficient (B h) ^ 2

noncomputable def weightedKraus {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) : Mat d := ∑ h, coefficient (B h) • B h

noncomputable def sandwich {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (X : Mat d) : Mat d := ∑ h, B h * X * B h

theorem centered_trace {d : ℕ} (hd : 0 < d) (B : Mat d) :
    Matrix.trace (centered B) = 0 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  simp [centered, coefficient, Matrix.trace_smul, hdC]

/-- Expansion of a centered square, without commuting arbitrary matrices. -/
theorem centered_square {d : ℕ} (B : Mat d) :
    (centered B) ^ 2 = B ^ 2 - (2 : ℂ) • (coefficient B • B) +
      coefficient B ^ 2 • (1 : Mat d) := by
  simp only [centered, pow_two, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Expansion of a centered sandwich; the input may be any complex matrix. -/
theorem centered_sandwich {d : ℕ} (B X : Mat d) :
    centered B * X * centered B = B * X * B -
      coefficient B • (B * X) - coefficient B • (X * B) +
      coefficient B ^ 2 • X := by
  simp only [centered, pow_two, sub_mul, mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Sum of centered squares, using completeness of the original family. -/
theorem gram_expansion {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (hcomplete : ∑ h, B h ^ 2 = (1 : Mat d)) :
    gram B = (1 + coefficientSquares B) • (1 : Mat d) -
      (2 : ℂ) • weightedKraus B := by
  unfold gram
  simp only [centered_square, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hcomplete, ← Finset.smul_sum, ← Finset.sum_smul]
  change (1 : Mat d) - (2 : ℂ) • weightedKraus B +
    coefficientSquares B • (1 : Mat d) = _
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The weighted sum of the centered matrices. -/
theorem weighted_centered {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) :
    (∑ h, coefficient (B h) • centered (B h)) =
      weightedKraus B - coefficientSquares B • (1 : Mat d) := by
  simp only [centered, smul_sub, smul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ← pow_two]
  rfl

/-- The exact centered completeness relation used in the paper. -/
theorem centered_completeness {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (hcomplete : ∑ h, B h ^ 2 = (1 : Mat d)) :
    (2 : ℂ) • (∑ h, coefficient (B h) • centered (B h)) =
      (1 - coefficientSquares B) • (1 : Mat d) - gram B := by
  rw [weighted_centered, gram_expansion B hcomplete]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The full finite noncommutative sandwich expansion. -/
theorem centered_sandwich_sum {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (X : Mat d) :
    sandwich (fun h => centered (B h)) X =
      sandwich B X - weightedKraus B * X - X * weightedKraus B +
        coefficientSquares B • X := by
  have hleft : (∑ h, coefficient (B h) • (B h * X)) =
      weightedKraus B * X := by
    simp only [weightedKraus, Finset.sum_mul, Matrix.smul_mul]
  have hright : (∑ h, coefficient (B h) • (X * B h)) =
      X * weightedKraus B := by
    simp only [weightedKraus, Finset.mul_sum, Matrix.mul_smul]
  simp only [sandwich, centered_sandwich, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hleft, hright, ← Finset.sum_smul]
  rfl

/-- Main channel-algebra identity. No input/Kraus commutation is assumed. -/
theorem centered_channel_identity {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (hcomplete : ∑ h, B h ^ 2 = (1 : Mat d))
    (X : Mat d) :
    sandwich B X - X = sandwich (fun h => centered (B h)) X -
      (1 / 2 : ℂ) • (gram B * X + X * gram B) := by
  rw [centered_sandwich_sum, gram_expansion B hcomplete]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The exact trace budget in the paper's final norm estimate. -/
theorem gram_trace {κ : Type*} [Fintype κ] {d : ℕ}
    (hd : 0 < d) (B : κ → Mat d)
    (hcomplete : ∑ h, B h ^ 2 = (1 : Mat d)) :
    Matrix.trace (gram B) = (d : ℂ) * (1 - coefficientSquares B) := by
  have h := congrArg Matrix.trace (centered_completeness B hcomplete)
  simp only [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, centered_trace hd, smul_eq_mul,
    mul_zero, Finset.sum_const_zero] at h
  have hzero : (1 - coefficientSquares B) * (d : ℂ) -
      Matrix.trace (gram B) = 0 := h.symm
  rw [← sub_eq_zero.mp hzero, mul_comm]

/-- The sandwich map is trace-preserving under square completeness.
For physical Kraus interpretation one also needs self-adjoint matrices. -/
theorem sandwich_trace {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (hcomplete : ∑ h, B h ^ 2 = (1 : Mat d))
    (X : Mat d) : Matrix.trace (sandwich B X) = Matrix.trace X := by
  unfold sandwich
  rw [Matrix.trace_sum]
  calc
    (∑ h, Matrix.trace (B h * X * B h)) =
        ∑ h, Matrix.trace (X * B h ^ 2) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_two]
    _ = Matrix.trace (X * ∑ h, B h ^ 2) := by
      simp only [Finset.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace X := by rw [hcomplete, mul_one]

/-- A Hermitian matrix has a conjugation-fixed trace coefficient. -/
theorem coefficient_star {d : ℕ} (B : Mat d)
    (hB : B.conjTranspose = B) : star (coefficient B) = coefficient B := by
  have ht : star (Matrix.trace B) = Matrix.trace B := by
    rw [← Matrix.trace_conjTranspose, hB]
  simp only [coefficient, star_div₀, ht, star_natCast]

/-- Centering preserves Hermitian symmetry, stated with explicit adjoints. -/
theorem centered_conjTranspose {d : ℕ} (B : Mat d)
    (hB : B.conjTranspose = B) : (centered B).conjTranspose = centered B := by
  simp only [centered, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, coefficient_star B hB, hB]

/-- In the Hermitian case the centered sum of squares is a true Gram sum. -/
theorem gram_as_adjoint_squares {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Mat d) (hB : ∀ h, (B h).conjTranspose = B h) :
    gram B = ∑ h, (centered (B h)).conjTranspose * centered (B h) := by
  unfold gram
  apply Finset.sum_congr rfl
  intro h _
  rw [centered_conjTranspose (B h) (hB h), pow_two]

end Research.KrausAlgebra
