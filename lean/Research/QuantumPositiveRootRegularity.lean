import Research.QuantumDiamond
import Research.QuantumTensorization
import Mathlib.Analysis.Matrix

/-!
# Measurability of the actual positive-Gram recovery matrices

On each bounded positive matrix set, squaring is a continuous injection from
a compact space into the matrix space. Its inverse therefore preserves
Borel measurability. This finite-dimensional argument handles zero
singular values and avoids any regularity premise about chosen eigenvectors.
-/

namespace Research.QuantumPositiveRootRegularity

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open MeasureTheory Topology
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumRecoveryMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem continuous_hsSq : Continuous (fun A : Mat n => hsSq A) := by
  unfold hsSq Research.BornConservation.bornWeight
  fun_prop

omit [DecidableEq n] in
/-- Positivity is a closed finite-dimensional condition, proved through
its actual Hermitian and quadratic-form definition. -/
theorem isClosed_posSemidef : IsClosed {A : Mat n | A.PosSemidef} := by
  change IsClosed ({A : Mat n | A.conjTranspose = A} ∩
    {A : Mat n | ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ (A *ᵥ x)})
  apply (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_le continuous_const
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

omit [DecidableEq n] in
theorem matrix_norm_le_sqrt_hsSq (A : Mat n) : ‖A‖ ≤ Real.sqrt (hsSq A) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  have h₁ : Complex.normSq (A i j) ≤ ∑ k, Complex.normSq (A i k) :=
    Finset.single_le_sum (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  have h₂ : (∑ k, Complex.normSq (A i k)) ≤ hsSq A :=
    Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _))
      (Finset.mem_univ i)
  rw [Real.le_sqrt (norm_nonneg _) (hsSq_nonneg _)]
  simpa only [Complex.sq_norm] using h₁.trans h₂

abbrev RootBall (n : Type*) [Fintype n] (M : ℝ) :=
  {A : Mat n // A.PosSemidef ∧ hsSq A ≤ M}

omit [DecidableEq n] in
theorem isCompact_rootBall (M : ℝ) :
    IsCompact {A : Mat n | A.PosSemidef ∧ hsSq A ≤ M} := by
  have hc : IsClosed {A : Mat n | A.PosSemidef ∧ hsSq A ≤ M} :=
    isClosed_posSemidef.inter (isClosed_le continuous_hsSq continuous_const)
  apply (isCompact_closedBall (0 : Mat n) (Real.sqrt M)).of_isClosed_subset hc
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (matrix_norm_le_sqrt_hsSq A).trans (Real.sqrt_le_sqrt hA.2)

theorem sqrt_gram_hsSq {m : Type*} [Fintype m] (A : Matrix m n ℂ) :
    hsSq (CFC.sqrt (A.conjTranspose * A)) = hsSq A := by
  have hp : (CFC.sqrt (A.conjTranspose * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  rw [hsSq_hermitian hp.isHermitian,
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg]
  unfold realTrace
  rw [Matrix.trace_mul_comm]
  exact realTrace_gram A

/-- A measurable family of actual branch matrices with a proved finite HS
bound has measurable positive-Gram recovery matrices, including rank loss. -/
theorem measurable_sqrt_gram_of_bound {m Ω : Type*} [Fintype m] [MeasurableSpace Ω]
    (A : Ω → Matrix m n ℂ) (hA : Measurable A) (M : ℝ)
    (hbound : ∀ ω, hsSq (A ω) ≤ M) :
    Measurable (fun ω => CFC.sqrt ((A ω).conjTranspose * A ω)) := by
  let D := RootBall n M
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_rootBall (n := n) M)
  let sq : D → Mat n := fun B => B.val * B.val
  have hsq : Continuous sq := continuous_subtype_val.matrix_mul continuous_subtype_val
  have hinj : Function.Injective sq := by
    intro B C h
    apply Subtype.ext
    have hB := CFC.sqrt_sq B.val B.property.1.nonneg
    have hC := CFC.sqrt_sq C.val C.property.1.nonneg
    calc
      B.val = CFC.sqrt (B.val ^ 2) := hB.symm
      _ = CFC.sqrt (C.val ^ 2) := congrArg CFC.sqrt (by simpa only [pow_two] using h)
      _ = C.val := hC
  have hemb : MeasurableEmbedding sq := (hsq.isClosedEmbedding hinj).measurableEmbedding
  let root : Ω → D := fun ω => ⟨CFC.sqrt ((A ω).conjTranspose * A ω),
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _), by
      rw [sqrt_gram_hsSq]
      exact hbound ω⟩
  have hcomp : sq ∘ root = fun ω => (A ω).conjTranspose * A ω := by
    funext ω
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hr : Measurable root := hemb.measurable_comp_iff.mp (by
    rw [hcomp]
    have hm : Measurable (fun B : Matrix m n ℂ => B.conjTranspose * B) :=
      (show Continuous (fun B : Matrix m n ℂ => B.conjTranspose * B) by fun_prop).measurable
    exact hm.comp' hA)
  exact measurable_subtype_coe.comp' hr

end Research.QuantumPositiveRootRegularity
