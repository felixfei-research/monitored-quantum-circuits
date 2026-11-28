import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Born-weighted reference conservation for a finite complete instrument

The coefficient convention is
`|psi⟩ = sum r q, C r q |r⟩ |q⟩`.  A Kraus matrix `K : Matrix O Q ℂ`
therefore sends the coefficient matrix to `C * K.transpose`.  Its
unnormalized reference marginal is the Gram matrix `D * D.conjTranspose`.
The transpose in this convention is essential.

Sources: monitored-circuit manuscript, modules 02_resources_born.tex
(physical Born weight) and 09_encoding_recovery.tex (reference marginal,
zero branches, and the finite-instrument conservation used in the
matrix-martingale argument).

This file proves the finite-dimensional matrix identities for arbitrary
finite index types. It does not construct the circuit's Haar-Choi POVM,
prove its integral completeness, or formalize a stochastic process.
-/

namespace Research.BornConservation

open scoped BigOperators Matrix

variable {R Q O H : Type*}

/-- Reference marginal of the unnormalized bipartite pure coefficient matrix. -/
def reference [Fintype Q] (C : Matrix R Q ℂ) : Matrix R R ℂ :=
  C * Cᴴ

/-- Squared coefficient norm, equal to the trace of the reference marginal. -/
def bornWeight [Fintype R] [Fintype Q] (C : Matrix R Q ℂ) : ℝ :=
  ∑ r, ∑ q, Complex.normSq (C r q)

/-- The physical branch amplitude when `K` acts on the second system. -/
def branch [Fintype Q] (C : Matrix R Q ℂ) (K : Matrix O Q ℂ) : Matrix R O ℂ :=
  C * Kᵀ

theorem trace_reference [Fintype R] [Fintype Q] (C : Matrix R Q ℂ) :
    Matrix.trace (reference C) = (bornWeight C : ℂ) := by
  simp only [reference, bornWeight, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_sum]

theorem bornWeight_nonneg [Fintype R] [Fintype Q] (C : Matrix R Q ℂ) :
    0 ≤ bornWeight C := by
  exact Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun q _ => Complex.normSq_nonneg (C r q)

/-- Zero Born weight forces every branch amplitude to vanish. -/
theorem bornWeight_eq_zero_iff [Fintype R] [Fintype Q] (C : Matrix R Q ℂ) :
    bornWeight C = 0 ↔ C = 0 := by
  constructor
  · intro h
    have hr : ∀ r, (∑ q, Complex.normSq (C r q)) = 0 := by
      exact fun r =>
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun r _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg (C r q))).mp
          h r (Finset.mem_univ r)
    ext r q
    apply Complex.normSq_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ => Complex.normSq_nonneg (C r q))).mp (hr r) q (Finset.mem_univ q)
  · intro h
    simp [bornWeight, h]

theorem reference_eq_zero_of_bornWeight_eq_zero [Fintype R] [Fintype Q]
    (C : Matrix R Q ℂ) (h : bornWeight C = 0) : reference C = 0 := by
  rw [(bornWeight_eq_zero_iff C).mp h]
  simp [reference]

/-- The reference-side effect is the transpose of `Kᴴ * K`, not that effect
itself. This matches the manuscript's transposed Bell-reference formula. -/
theorem reference_branch [Fintype Q] [Fintype O]
    (C : Matrix R Q ℂ) (K : Matrix O Q ℂ) :
    reference (branch C K) = C * (Kᴴ * K)ᵀ * Cᴴ := by
  simp only [reference, branch, Matrix.conjTranspose_mul, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose, Matrix.mul_assoc]

/-- A complete finite instrument preserves the sum of unnormalized reference
marginals. All records are included in the sum. -/
theorem sum_reference_branch [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype H]
    (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1) :
    (∑ h, reference (branch C (K h))) = reference C := by
  simp_rw [reference_branch]
  calc
    (∑ h, C * ((K h)ᴴ * K h)ᵀ * Cᴴ) =
        C * (∑ h, (K h)ᴴ * K h)ᵀ * Cᴴ := by
      rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
    _ = reference C := by simp [hcomplete, reference]

/-- Branch Born weights add to the squared norm of the input. -/
theorem sum_bornWeight_branch [Fintype R] [Fintype Q] [DecidableEq Q]
    [Fintype O] [Fintype H] (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1) :
    (∑ h, bornWeight (branch C (K h))) = bornWeight C := by
  have h := congrArg (fun A => (Matrix.trace A).re)
    (sum_reference_branch C K hcomplete)
  simpa only [Matrix.trace_sum, trace_reference, Complex.re_sum, Complex.ofReal_re] using h

/-- For normalized input, the complete set of physical branch weights is a
probability vector. -/
theorem sum_bornWeight_branch_eq_one [Fintype R] [Fintype Q] [DecidableEq Q]
    [Fintype O] [Fintype H] (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1) (hnorm : bornWeight C = 1) :
    (∑ h, bornWeight (branch C (K h))) = 1 := by
  rw [sum_bornWeight_branch C K hcomplete, hnorm]

/-- At zero weight this expression is the zero matrix. Weighted reconstruction
remains valid there, without conditioning away the branch. -/
noncomputable def normalizedReference [Fintype R] [Fintype Q]
    (C : Matrix R Q ℂ) : Matrix R R ℂ :=
  (bornWeight C : ℂ)⁻¹ • reference C

/-- A branch with nonzero Born weight has a trace-one normalized marginal. -/
theorem trace_normalizedReference [Fintype R] [Fintype Q]
    (C : Matrix R Q ℂ) (h : bornWeight C ≠ 0) :
    Matrix.trace (normalizedReference C) = 1 := by
  simp [normalizedReference, Matrix.trace_smul, trace_reference, smul_eq_mul, h]

/-- Born-weighted reconstruction is exact, including zero-weight branches. -/
theorem bornWeight_smul_normalizedReference [Fintype R] [Fintype Q]
    (C : Matrix R Q ℂ) :
    (bornWeight C : ℂ) • normalizedReference C = reference C := by
  by_cases h : bornWeight C = 0
  · simp [h, reference_eq_zero_of_bornWeight_eq_zero C h]
  · simp [normalizedReference, smul_smul, h]

/-- A zero-probability record may be assigned any conditional matrix without
affecting weighted reconstruction. The specified normalized value is required
only on nonzero branches. -/
theorem bornWeight_smul_reference_of_nonzero [Fintype R] [Fintype Q]
    (C : Matrix R Q ℂ) (ρ : Matrix R R ℂ)
    (hρ : bornWeight C ≠ 0 → ρ = normalizedReference C) :
    (bornWeight C : ℂ) • ρ = reference C := by
  by_cases h : bornWeight C = 0
  · simp [h, reference_eq_zero_of_bornWeight_eq_zero C h]
  · rw [hρ h]
    exact bornWeight_smul_normalizedReference C

/-- The Born-weighted average of conditional reference matrices is the input
reference marginal, for every complete finite instrument. -/
theorem sum_bornWeight_smul_normalizedReference [Fintype R] [Fintype Q]
    [DecidableEq Q] [Fintype O] [Fintype H]
    (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1) :
    (∑ h, (bornWeight (branch C (K h)) : ℂ) • normalizedReference (branch C (K h))) =
      reference C := by
  simp_rw [bornWeight_smul_normalizedReference]
  exact sum_reference_branch C K hcomplete

/-- The same conservation law permits arbitrary values on impossible records. -/
theorem sum_bornWeight_smul_reference_of_nonzero [Fintype R] [Fintype Q]
    [DecidableEq Q] [Fintype O] [Fintype H]
    (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ) (ρ : H → Matrix R R ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1)
    (hρ : ∀ h, bornWeight (branch C (K h)) ≠ 0 →
      ρ h = normalizedReference (branch C (K h))) :
    (∑ h, (bornWeight (branch C (K h)) : ℂ) • ρ h) = reference C := by
  calc
    (∑ h, (bornWeight (branch C (K h)) : ℂ) • ρ h) =
        ∑ h, reference (branch C (K h)) :=
      Finset.sum_congr rfl fun h _ =>
        bornWeight_smul_reference_of_nonzero (branch C (K h)) (ρ h) (hρ h)
    _ = reference C := sum_reference_branch C K hcomplete

/-- Conditional branch weights are nonnegative. At a zero-weight parent their
ratio is defined to be zero; it is a probability row only for nonzero parents. -/
theorem conditionalBornWeight_nonneg [Fintype R] [Fintype Q] [Fintype O]
    (C : Matrix R Q ℂ) (K : Matrix O Q ℂ) :
    0 ≤ bornWeight (branch C K) / bornWeight C :=
  div_nonneg (bornWeight_nonneg _) (bornWeight_nonneg _)

/-- Dividing the child Born weights by a nonzero parent weight gives a complete
conditional probability row. -/
theorem sum_conditionalBornWeight [Fintype R] [Fintype Q] [DecidableEq Q]
    [Fintype O] [Fintype H] (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1) (hparent : bornWeight C ≠ 0) :
    (∑ h, bornWeight (branch C (K h)) / bornWeight C) = 1 := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_bornWeight_branch C K hcomplete, mul_inv_cancel₀ hparent]

/-- Conditional reference matrices have the normalized parent as their exact
conditional barycenter. This algebraic identity also holds for a zero parent
with our zero convention; probability normalization requires a nonzero parent. -/
theorem conditional_reference_barycenter [Fintype R] [Fintype Q] [DecidableEq Q]
    [Fintype O] [Fintype H] (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1) :
    (∑ h, ((bornWeight (branch C (K h)) / bornWeight C : ℝ) : ℂ) •
      normalizedReference (branch C (K h))) = normalizedReference C := by
  calc
    (∑ h, ((bornWeight (branch C (K h)) / bornWeight C : ℝ) : ℂ) •
        normalizedReference (branch C (K h))) =
        (bornWeight C : ℂ)⁻¹ • (∑ h, (bornWeight (branch C (K h)) : ℂ) •
          normalizedReference (branch C (K h))) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [smul_smul, Complex.ofReal_div, div_eq_mul_inv, mul_comm]
    _ = normalizedReference C := by
      rw [sum_bornWeight_smul_normalizedReference C K hcomplete]
      rfl

end Research.BornConservation
