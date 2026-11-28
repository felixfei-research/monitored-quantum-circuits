import Research.ChoiHilbertNorm
import Research.QuantumHSCompression

/-!
# Actual Haar reference compression for an arbitrary fixed coisometry

The local random compression is evaluated using the proved Choi covariance.
The coefficient matrices are built from the actual rows of P; their trace
and Hilbert--Schmidt identities are consequences of PP†=I.
-/

namespace Research.HaarCompression

open scoped BigOperators Matrix
open MeasureTheory Research.ChoiHilbertNorm

section Algebra

variable {n m : Type*} [Fintype n] [Fintype m]

noncomputable def blockCoeff (A X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  fun i j => A i.1 j.1 * X i.2 j.2

theorem blockCoeff_trace (A X : Matrix n n ℂ) :
    Matrix.trace (blockCoeff A X) = Matrix.trace A * Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag_apply, blockCoeff, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact (Finset.mul_sum _ _ _).symm

theorem blockCoeff_leftTrace (A X : Matrix n n ℂ) :
    leftTrace (blockCoeff A X) = Matrix.trace A • X := by
  ext b d
  simp [leftTrace, blockCoeff, Matrix.trace, Finset.sum_mul]

theorem blockCoeff_rightTrace (A X : Matrix n n ℂ) :
    rightTrace (blockCoeff A X) = Matrix.trace X • A := by
  ext a c
  simp [rightTrace, blockCoeff, Matrix.trace, Finset.mul_sum, mul_comm]

theorem hsSq_smul {k l : Type*} [Fintype k] [Fintype l]
    (c : ℂ) (X : Matrix k l ℂ) :
    hsSq (c • X) = Complex.normSq c * hsSq X := by
  simp [hsSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem blockCoeff_hsSq (A X : Matrix n n ℂ) :
    hsSq (blockCoeff A X) = hsSq A * hsSq X := by
  simp only [hsSq, blockCoeff, Fintype.sum_prod_type, Complex.normSq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.mul_sum]

theorem hsPair_sub_left (A B C : Matrix n n ℂ) :
    hsPair (A - B) C = hsPair A C - hsPair B C := by
  simp [hsPair, sub_mul, Finset.sum_sub_distrib]

theorem hsPair_sub_right (A B C : Matrix n n ℂ) :
    hsPair A (B - C) = hsPair A B - hsPair A C := by
  simp [hsPair, star_sub, mul_sub, Finset.sum_sub_distrib]

theorem hsPair_smul_left (A B : Matrix n n ℂ) (c : ℂ) :
    hsPair (c • A) B = c * hsPair A B := by
  simp [hsPair, mul_assoc, Finset.mul_sum]

theorem hsPair_smul_right (A B : Matrix n n ℂ) (c : ℂ) :
    hsPair A (c • B) = star c * hsPair A B := by
  simp [hsPair, star_mul, mul_left_comm, mul_comm, Finset.mul_sum]

theorem hsPair_sum_left {ι : Type*} [Fintype ι]
    (F : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    hsPair (∑ t, F t) A = ∑ t, hsPair (F t) A := by
  simp only [hsPair, Matrix.sum_apply, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ t, ∑ j, F t i j * star (A i j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm


theorem hsPair_sum_right {ι : Type*} [Fintype ι]
    (A : Matrix n n ℂ) (F : ι → Matrix n n ℂ) :
    hsPair A (∑ t, F t) = ∑ t, hsPair A (F t) := by
  simp only [hsPair, Matrix.sum_apply, star_sum, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ t, ∑ j, A i j * star (F t i j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

noncomputable def rowEffect (P : Matrix m n ℂ) (r s : m) : Matrix n n ℂ :=
  fun a c => P r a * star (P s c)

noncomputable def meanEffect (P : Matrix m n ℂ) : Matrix n n ℂ :=
  ∑ t, rowEffect P t t

variable [DecidableEq m]

noncomputable def centeredEffect (P : Matrix m n ℂ) (r s : m) : Matrix n n ℂ :=
  if r = s then rowEffect P r s - (Fintype.card m : ℂ)⁻¹ • meanEffect P
  else rowEffect P r s

omit [Fintype m] in
theorem coisometry_row (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (r s : m) :
    (∑ a, P r a * star (P s a)) = if r = s then 1 else 0 := by
  have h := congrFun (congrFun hP r) s
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

omit [Fintype m] in
theorem rowEffect_trace (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (r s : m) :
    Matrix.trace (rowEffect P r s) = if r = s then 1 else 0 :=
  coisometry_row P hP r s

omit [Fintype m] in
theorem rowEffect_pair (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (r s t u : m) :
    hsPair (rowEffect P r s) (rowEffect P t u) = if r = t ∧ s = u then 1 else 0 := by
  calc
    _ = (∑ a, P r a * star (P t a)) * (∑ c, P u c * star (P s c)) := by
      simp only [hsPair, rowEffect, star_mul, star_star]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      rw [coisometry_row P hP, coisometry_row P hP]
      split_ifs <;> simp_all

theorem meanEffect_trace (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) :
    Matrix.trace (meanEffect P) = Fintype.card m := by
  rw [meanEffect, Matrix.trace_sum]
  simp_rw [rowEffect_trace P hP]
  simp

theorem rowEffect_mean_pair (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (r s : m) :
    hsPair (rowEffect P r s) (meanEffect P) = if r = s then 1 else 0 := by
  rw [meanEffect, hsPair_sum_right]
  simp_rw [rowEffect_pair P hP]
  simp [ite_and, eq_comm]

theorem meanEffect_row_pair (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (r s : m) :
    hsPair (meanEffect P) (rowEffect P r s) = if r = s then 1 else 0 := by
  rw [meanEffect, hsPair_sum_left]
  simp_rw [rowEffect_pair P hP]
  simp [ite_and]

theorem meanEffect_pair (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) :
    hsPair (meanEffect P) (meanEffect P) = Fintype.card m := by
  rw [meanEffect, hsPair_sum_left]
  change (∑ t, hsPair (rowEffect P t t) (meanEffect P)) = _
  simp_rw [rowEffect_mean_pair P hP]
  simp

theorem centeredEffect_trace (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (r s : m) :
    Matrix.trace (centeredEffect P r s) = 0 := by
  have hd : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  by_cases hrs : r = s
  · subst s
    rw [centeredEffect, if_pos rfl, Matrix.trace_sub, Matrix.trace_smul,
      meanEffect_trace P hP, rowEffect_trace P hP]
    simp [hd]
  · rw [centeredEffect, if_neg hrs, rowEffect_trace P hP, if_neg hrs]

theorem centeredEffect_pair (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (r s : m) :
    hsPair (centeredEffect P r s) (centeredEffect P r s) =
      1 - if r = s then (Fintype.card m : ℂ)⁻¹ else 0 := by
  have hd : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  by_cases hrs : r = s
  · subst s
    simp only [centeredEffect, hsPair_sub_left, hsPair_sub_right,
      hsPair_smul_left, hsPair_smul_right, star_inv₀, star_natCast,
      rowEffect_pair P hP, rowEffect_mean_pair P hP, meanEffect_row_pair P hP,
      meanEffect_pair P hP, and_self, ite_true]
    field_simp
    ring
  · simp [centeredEffect, hrs, rowEffect_pair P hP]

theorem centeredEffect_hsSq (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (r s : m) :
    hsSq (centeredEffect P r s) =
      1 - if r = s then (Fintype.card m : ℝ)⁻¹ else 0 := by
  have h := centeredEffect_pair hm P hP r s
  rw [hsPair_self] at h
  apply Complex.ofReal_injective
  by_cases hrs : r = s
  · simpa only [if_pos hrs, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_natCast] using h
  · simpa only [if_neg hrs, sub_zero, Complex.ofReal_one] using h

theorem centeredEffect_sum_hsSq (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) :
    (∑ r, ∑ s, hsSq (centeredEffect P r s)) = (Fintype.card m : ℝ) ^ 2 - 1 := by
  have hd : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp_rw [centeredEffect_hsSq hm P hP]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  field_simp

end Algebra

section CompressionMap

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

noncomputable def entryPair (A Y : Matrix n n ℂ) : ℂ := ∑ a, ∑ c, A a c * Y a c

noncomputable def conjugated (X : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    Matrix n n ℂ := U.val * X * U.val.conjTranspose

noncomputable def compressed (P : Matrix m n ℂ) (X : Matrix n n ℂ)
    (U : Matrix.unitaryGroup n ℂ) : Matrix m m ℂ :=
  P * conjugated X U * P.conjTranspose

variable [DecidableEq m]

/-- The actual normalized compression followed by removal of its scalar
reference component; multiplication and the retained output space are explicit. -/
noncomputable def haarCompression (P : Matrix m n ℂ) (X : Matrix n n ℂ)
    (U : Matrix.unitaryGroup n ℂ) : Matrix m m ℂ :=
  ((Fintype.card n : ℂ) / Fintype.card m) •
    Research.QuantumHSCompression.tracelessPart (compressed P X U)

omit [DecidableEq m] [DecidableEq n] in
theorem entryPair_sub (A B Y : Matrix n n ℂ) :
    entryPair (A - B) Y = entryPair A Y - entryPair B Y := by
  simp [entryPair, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq m] [DecidableEq n] in
theorem entryPair_smul (A Y : Matrix n n ℂ) (c : ℂ) :
    entryPair (c • A) Y = c * entryPair A Y := by
  simp [entryPair, mul_assoc, Finset.mul_sum]

omit [DecidableEq m] [DecidableEq n] in
theorem entryPair_sum {ι : Type*} [Fintype ι]
    (F : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    entryPair (∑ t, F t) Y = ∑ t, entryPair (F t) Y := by
  simp only [entryPair, Matrix.sum_apply, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ t, ∑ c, F t a c * Y a c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
theorem rowEffect_entryPair (P : Matrix m n ℂ) (Y : Matrix n n ℂ) (r s : m) :
    entryPair (rowEffect P r s) Y = (P * Y * P.conjTranspose) r s := by
  simp only [entryPair, rowEffect, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq m] [DecidableEq n] in
theorem meanEffect_entryPair (P : Matrix m n ℂ) (Y : Matrix n n ℂ) :
    entryPair (meanEffect P) Y = Matrix.trace (P * Y * P.conjTranspose) := by
  rw [meanEffect, entryPair_sum]
  simp_rw [rowEffect_entryPair]
  rfl

omit [DecidableEq n] in
theorem centeredEffect_entryPair (P : Matrix m n ℂ) (Y : Matrix n n ℂ) (r s : m) :
    entryPair (centeredEffect P r s) Y =
      Research.QuantumHSCompression.tracelessPart (P * Y * P.conjTranspose) r s := by
  simp only [centeredEffect, Research.QuantumHSCompression.tracelessPart,
    Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_inv, Complex.ofReal_natCast]
  by_cases hrs : r = s
  · simp only [if_pos hrs, entryPair_sub, entryPair_smul,
      rowEffect_entryPair, meanEffect_entryPair]
  · simp only [if_neg hrs, rowEffect_entryPair, sub_zero]

omit [DecidableEq m] in
theorem measurement_blockCoeff (A X : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    measurement (blockCoeff A X) U = (Fintype.card n : ℂ) * entryPair A (conjugated X U) := by
  simp only [measurement]
  congr 1
  simp only [blockCoeff, entryPair, conjugated, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem haarCompression_entry (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (X : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) (r s : m) :
    haarCompression P X U r s = (Fintype.card m : ℂ)⁻¹ *
      centered (blockCoeff (centeredEffect P r s) X) U := by
  simp only [centered, blockCoeff_trace, centeredEffect_trace hm P hP, zero_mul, sub_zero]
  rw [measurement_blockCoeff, centeredEffect_entryPair]
  simp only [haarCompression, compressed, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Trace removal commutes with the deterministic normalization, so this is
exactly the manuscript's K=J−(I/d)Tr(J), J=(a/d)PUXU†P†. -/
theorem haarCompression_eq_traceless_normalized
    (P : Matrix m n ℂ) (X : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    haarCompression P X U = Research.QuantumHSCompression.tracelessPart
      (((Fintype.card n : ℂ) / Fintype.card m) • compressed P X U) := by
  ext r s
  simp only [haarCompression, Research.QuantumHSCompression.tracelessPart,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.trace_smul,
    smul_eq_mul]
  by_cases hrs : r = s
  · simp only [if_pos hrs]
    ring
  · simp only [if_neg hrs, sub_zero]

/-- Joint continuity needed for product-Haar integration of the actual map. -/
theorem continuous_haarCompression (P : Matrix m n ℂ) :
    Continuous (fun z : Matrix n n ℂ × Matrix.unitaryGroup n ℂ =>
      haarCompression P z.1 z.2) := by
  unfold haarCompression compressed conjugated Research.QuantumHSCompression.tracelessPart
    Matrix.trace Matrix.diag
  fun_prop

omit [Fintype m] [DecidableEq m] in
theorem tracelessPart_isHermitian (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (Research.QuantumHSCompression.tracelessPart X).IsHermitian := by
  have ht : star (Matrix.trace X) = Matrix.trace X :=
    (Matrix.trace_conjTranspose X).symm.trans (congrArg Matrix.trace hX.eq)
  apply hX.sub
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  change star (Complex.ofReal ((Fintype.card n : ℝ)⁻¹) * Matrix.trace X) = _
  rw [star_mul, ht]
  simp [mul_comm]

/-- The compression preserves Hermitian inputs pointwise for every unitary;
no positivity assumption on intermediate interface terms is needed. -/
theorem haarCompression_isHermitian (P : Matrix m n ℂ) (X : Matrix n n ℂ)
    (hX : X.IsHermitian) (U : Matrix.unitaryGroup n ℂ) :
    (haarCompression P X U).IsHermitian := by
  have hZ : (compressed P X U).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose P
      (Matrix.isHermitian_mul_mul_conjTranspose U.val hX)
  have hc : IsSelfAdjoint ((Fintype.card n : ℂ) / Fintype.card m) := by
    simp [IsSelfAdjoint]
  exact hc.smul (tracelessPart_isHermitian _ hZ)

end CompressionMap

section Haar

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

omit [DecidableEq m] in
theorem centered_block_covariance (hn : 2 ≤ Fintype.card n)
    (A X : Matrix n n ℂ) (hA : Matrix.trace A = 0) :
    (∫ U, Complex.normSq (centered (blockCoeff A X) U) ∂μ) =
      hsSq A * (((Fintype.card n : ℝ) ^ 2 * hsSq X -
        (Fintype.card n : ℝ) * Complex.normSq (Matrix.trace X)) /
          ((Fintype.card n : ℝ) ^ 2 - 1)) := by
  rw [centered_covariance_sq μ hn, blockCoeff_hsSq,
    blockCoeff_leftTrace, blockCoeff_rightTrace, blockCoeff_trace, hA,
    hsSq_smul, hsSq_smul]
  simp only [Complex.normSq_zero, zero_mul, zero_add]
  ring

omit [μ.IsMulLeftInvariant] in
theorem integrable_haarCompression_entry (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (X : Matrix n n ℂ) (r s : m) :
    Integrable (fun U => haarCompression P X U r s) μ := by
  simp_rw [haarCompression_entry hm P hP]
  exact ((integrable_measurement μ (blockCoeff (centeredEffect P r s) X)).sub
    (integrable_const _)).const_mul _

theorem haarCompression_entry_mean_zero (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (X : Matrix n n ℂ) (r s : m) :
    (∫ U, haarCompression P X U r s ∂μ) = 0 := by
  simp_rw [haarCompression_entry hm P hP]
  rw [integral_const_mul]
  have hcenter : (∫ U, centered (blockCoeff (centeredEffect P r s) X) U ∂μ) = 0 := by
    unfold centered
    rw [integral_sub (integrable_measurement μ _) (integrable_const _),
      measurement_integral]
    simp
  rw [hcenter, mul_zero]

omit [μ.IsMulLeftInvariant] in
theorem integrable_haarCompression_entry_normSq (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (X : Matrix n n ℂ) (r s : m) :
    Integrable (fun U => Complex.normSq (haarCompression P X U r s)) μ := by
  simp_rw [haarCompression_entry hm P hP, Complex.normSq_mul]
  exact (integrable_centered_normSq μ (blockCoeff (centeredEffect P r s) X)).const_mul _

omit [μ.IsMulLeftInvariant] in
theorem integrable_haarCompression_hsSq (hm : 0 < Fintype.card m)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (X : Matrix n n ℂ) :
    Integrable (fun U => hsSq (haarCompression P X U)) μ := by
  exact integrable_finset_sum _ (fun r _ => integrable_finset_sum _ (fun s _ =>
    integrable_haarCompression_entry_normSq μ hm P hP X r s))

theorem haarCompression_entry_covariance (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (X : Matrix n n ℂ) (r s : m) :
    (∫ U, Complex.normSq (haarCompression P X U r s) ∂μ) =
      ((Fintype.card m : ℝ) ^ 2)⁻¹ * hsSq (centeredEffect P r s) *
        (((Fintype.card n : ℝ) ^ 2 * hsSq X -
          (Fintype.card n : ℝ) * Complex.normSq (Matrix.trace X)) /
            ((Fintype.card n : ℝ) ^ 2 - 1)) := by
  simp_rw [haarCompression_entry hm P hP, Complex.normSq_mul]
  rw [integral_const_mul, centered_block_covariance μ hn _ X (centeredEffect_trace hm P hP r s)]
  simp only [Complex.normSq_inv, Complex.normSq_natCast, pow_two]
  ring

/-- Exact Haar reference-compression covariance for every fixed coisometry P.
No compressed-channel moment or contraction premise is assumed. -/
theorem haarCompression_covariance (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (X : Matrix n n ℂ) :
    (∫ U, hsSq (haarCompression P X U) ∂μ) =
      ((Fintype.card n : ℝ) ^ 2 * ((Fintype.card m : ℝ) ^ 2 - 1) /
        ((Fintype.card m : ℝ) ^ 2 * ((Fintype.card n : ℝ) ^ 2 - 1))) *
          hsSq (Research.QuantumHSCompression.tracelessPart X) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card n ≠ 0)
  have hd : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hden : (Fintype.card n : ℝ) ^ 2 - 1 ≠ 0 := by
    have hnR : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
    nlinarith
  change (∫ U, ∑ r, ∑ s, Complex.normSq (haarCompression P X U r s) ∂μ) = _
  rw [integral_finset_sum _ (fun r _ => integrable_finset_sum _ (fun s _ =>
    integrable_haarCompression_entry_normSq μ hm P hP X r s))]
  simp_rw [integral_finset_sum _ (fun s _ =>
    integrable_haarCompression_entry_normSq μ hm P hP X _ s)]
  simp_rw [haarCompression_entry_covariance μ hn hm P hP]
  have hsum (c d : ℝ) :
      (∑ r, ∑ s, c * hsSq (centeredEffect P r s) * d) =
        c * (∑ r, ∑ s, hsSq (centeredEffect P r s)) * d := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hsum, centeredEffect_sum_hsSq hm P hP]
  have hcenter : hsSq (Research.QuantumHSCompression.tracelessPart X) =
      hsSq X - (Fintype.card n : ℝ)⁻¹ * Complex.normSq (Matrix.trace X) :=
    Research.QuantumHSCompression.tracelessPart_hsSq X
  rw [hcenter]
  field_simp

/-- The exact Haar compression is a Hilbert--Schmidt contraction in mean
square whenever the retained dimension does not exceed the input dimension. -/
theorem haarCompression_hs_bound (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (X : Matrix n n ℂ) :
    (∫ U, hsSq (haarCompression P X U) ∂μ) ≤ hsSq X := by
  have hnR : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  have hmnR : (Fintype.card m : ℝ) ≤ Fintype.card n := by exact_mod_cast hmn
  have hden : 0 < (Fintype.card m : ℝ) ^ 2 * ((Fintype.card n : ℝ) ^ 2 - 1) := by
    apply mul_pos <;> nlinarith
  have hc : ((Fintype.card n : ℝ) ^ 2 * ((Fintype.card m : ℝ) ^ 2 - 1) /
      ((Fintype.card m : ℝ) ^ 2 * ((Fintype.card n : ℝ) ^ 2 - 1))) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg ((Fintype.card n : ℝ) - Fintype.card m)]
  rw [haarCompression_covariance μ hn hm P hP]
  calc
    _ ≤ 1 * hsSq (Research.QuantumHSCompression.tracelessPart X) :=
      mul_le_mul_of_nonneg_right hc (hsSq_nonneg _)
    _ = hsSq (Research.QuantumHSCompression.tracelessPart X) := one_mul _
    _ ≤ hsSq X := Research.QuantumHSCompression.tracelessPart_hsSq_le X

end Haar

end Research.HaarCompression
