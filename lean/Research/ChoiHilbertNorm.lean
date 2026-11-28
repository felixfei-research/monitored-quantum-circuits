import Research.HaarFourthMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual centered Choi measurement and Hilbert--Schmidt covariance

All Hilbert--Schmidt quantities below are explicit sums of squared complex
entries, so the default matrix supremum norm is never substituted for them.
-/

namespace Research.ChoiHilbertNorm

open scoped BigOperators Matrix
open MeasureTheory Research.HaarChoiCore Research.HaarFourthMoment

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def hsSq {m k : Type*} [Fintype m] [Fintype k]
    (X : Matrix m k ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

noncomputable def hsPair {m k : Type*} [Fintype m] [Fintype k]
    (X Y : Matrix m k ℂ) : ℂ := ∑ i, ∑ j, X i j * star (Y i j)

noncomputable def leftTrace (X : Matrix (n × n) (n × n) ℂ) : Matrix n n ℂ :=
  fun b d => ∑ a, X (a, b) (a, d)

noncomputable def rightTrace (X : Matrix (n × n) (n × n) ℂ) : Matrix n n ℂ :=
  fun a c => ∑ b, X (a, b) (c, b)

noncomputable def contract (K : (n × n) → (n × n) → (n × n) → (n × n) → ℂ)
    (X Y : Matrix (n × n) (n × n) ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, K i j k l * (X i j * star (Y k l))

def traceKernel (i j k l : n × n) : ℂ := if i = j ∧ k = l then 1 else 0
def hsKernel (i j k l : n × n) : ℂ := if i = k ∧ j = l then 1 else 0
def leftKernel (i j k l : n × n) : ℂ :=
  if i.1 = j.1 ∧ k.1 = l.1 ∧ i.2 = k.2 ∧ j.2 = l.2 then 1 else 0
def rightKernel (i j k l : n × n) : ℂ :=
  if i.1 = k.1 ∧ j.1 = l.1 ∧ i.2 = j.2 ∧ k.2 = l.2 then 1 else 0

theorem contract_trace (X Y : Matrix (n × n) (n × n) ℂ) :
    contract traceKernel X Y = Matrix.trace X * star (Matrix.trace Y) := by
  simp only [contract, traceKernel, ite_mul, one_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.trace, Matrix.diag_apply, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem contract_hs (X Y : Matrix (n × n) (n × n) ℂ) :
    contract hsKernel X Y = hsPair X Y := by
  simp only [contract, hsKernel, ite_mul, one_mul, zero_mul, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, hsPair]

theorem contract_left (X Y : Matrix (n × n) (n × n) ℂ) :
    contract leftKernel X Y = hsPair (leftTrace X) (leftTrace Y) := by
  simp only [contract, leftKernel, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, hsPair, leftTrace, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact Finset.sum_comm

theorem contract_right (X Y : Matrix (n × n) (n × n) ℂ) :
    contract rightKernel X Y = hsPair (rightTrace X) (rightTrace Y) := by
  simp only [contract, rightKernel, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, hsPair, rightTrace, star_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm

omit [DecidableEq n] in
private theorem contract_add (K L : (n × n) → (n × n) → (n × n) → (n × n) → ℂ)
    (X Y : Matrix (n × n) (n × n) ℂ) :
    contract (fun i j k l => K i j k l + L i j k l) X Y =
      contract K X Y + contract L X Y := by
  simp [contract, add_mul, Finset.sum_add_distrib]

omit [DecidableEq n] in
private theorem contract_sub (K L : (n × n) → (n × n) → (n × n) → (n × n) → ℂ)
    (X Y : Matrix (n × n) (n × n) ℂ) :
    contract (fun i j k l => K i j k l - L i j k l) X Y =
      contract K X Y - contract L X Y := by
  simp [contract, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq n] in
private theorem contract_scale (K : (n × n) → (n × n) → (n × n) → (n × n) → ℂ)
    (X Y : Matrix (n × n) (n × n) ℂ) (c : ℂ) :
    contract (fun i j k l => c * K i j k l) X Y = c * contract K X Y := by
  simp [contract, mul_assoc, Finset.mul_sum]

omit [DecidableEq n] in
private theorem contract_div (K : (n × n) → (n × n) → (n × n) → (n × n) → ℂ)
    (X Y : Matrix (n × n) (n × n) ℂ) (c : ℂ) :
    contract (fun i j k l => K i j k l / c) X Y = contract K X Y / c := by
  simp [contract, div_mul_eq_mul_div, Finset.sum_div]

noncomputable def measurement (X : Matrix (n × n) (n × n) ℂ)
    (U : Matrix.unitaryGroup n ℂ) : ℂ :=
  (Fintype.card n : ℂ) * ∑ i, ∑ j, U i.1 i.2 * star (U j.1 j.2) * X i j

noncomputable def centered (X : Matrix (n × n) (n × n) ℂ)
    (U : Matrix.unitaryGroup n ℂ) : ℂ := measurement X U - Matrix.trace X

theorem measurement_product_expansion (X Y : Matrix (n × n) (n × n) ℂ)
    (U : Matrix.unitaryGroup n ℂ) :
    measurement X U * star (measurement Y U) =
      (Fintype.card n : ℂ) ^ 2 * ∑ i, ∑ j, ∑ k, ∑ l,
        fourthIntegrand i.1 i.2 l.1 l.2 j.1 j.2 k.1 k.2 U *
          (X i j * star (Y k l)) := by
  simp only [measurement, star_mul, star_natCast]
  calc
    _ = (Fintype.card n : ℂ) ^ 2 *
        ((∑ i, ∑ j, U i.1 i.2 * star (U j.1 j.2) * X i j) *
          star (∑ k, ∑ l, U k.1 k.2 * star (U l.1 l.2) * Y k l)) := by ring
    _ = _ := by
      congr 1
      simp only [star_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [fourthIntegrand, star_mul, star_star]
      ring

omit [Fintype n] in
private theorem kernel_factorizations (i j k l : n × n) :
    traceKernel i j k l =
      (if i.1 = j.1 ∧ l.1 = k.1 then 1 else 0) *
        (if i.2 = j.2 ∧ l.2 = k.2 then 1 else 0) ∧
    hsKernel i j k l =
      (if i.1 = k.1 ∧ l.1 = j.1 then 1 else 0) *
        (if i.2 = k.2 ∧ l.2 = j.2 then 1 else 0) ∧
    leftKernel i j k l =
      (if i.1 = j.1 ∧ l.1 = k.1 then 1 else 0) *
        (if i.2 = k.2 ∧ l.2 = j.2 then 1 else 0) ∧
    rightKernel i j k l =
      (if i.1 = k.1 ∧ l.1 = j.1 then 1 else 0) *
        (if i.2 = j.2 ∧ l.2 = k.2 then 1 else 0) := by
  have hi₁ : (i = j ∧ k = l) ↔
      ((i.1 = j.1 ∧ l.1 = k.1) ∧ (i.2 = j.2 ∧ l.2 = k.2)) := by
    simp only [Prod.ext_iff]
    aesop
  have hi₂ : (i = k ∧ j = l) ↔
      ((i.1 = k.1 ∧ l.1 = j.1) ∧ (i.2 = k.2 ∧ l.2 = j.2)) := by
    simp only [Prod.ext_iff]
    aesop
  have hi₃ : (i.1 = j.1 ∧ k.1 = l.1 ∧ i.2 = k.2 ∧ j.2 = l.2) ↔
      ((i.1 = j.1 ∧ l.1 = k.1) ∧ (i.2 = k.2 ∧ l.2 = j.2)) := by aesop
  have hi₄ : (i.1 = k.1 ∧ j.1 = l.1 ∧ i.2 = j.2 ∧ k.2 = l.2) ↔
      ((i.1 = k.1 ∧ l.1 = j.1) ∧ (i.2 = j.2 ∧ l.2 = k.2)) := by aesop
  simp only [traceKernel, hsKernel, leftKernel, rightKernel, hi₁, hi₂, hi₃, hi₄,
    ite_and, ite_mul, one_mul, zero_mul]
  simp

section Haar

variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

theorem entry_moment_kernel (hn : 2 ≤ Fintype.card n) (i j k l : n × n) :
    fourth μ i.1 i.2 l.1 l.2 j.1 j.2 k.1 k.2 =
      ((Fintype.card n : ℂ) * (traceKernel i j k l + hsKernel i j k l) -
        leftKernel i j k l - rightKernel i j k l) /
          ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1)) := by
  have hf := haar_fourth_moment μ hn i.1 i.2 l.1 l.2 j.1 j.2 k.1 k.2
  change fourth μ i.1 i.2 l.1 l.2 j.1 j.2 k.1 k.2 = _ at hf
  rw [hf]
  obtain ⟨ht, hh, hl, hr⟩ := kernel_factorizations i j k l
  rw [ht, hh, hl, hr]
  unfold pairDelta
  split_ifs <;> ring

omit [μ.IsMulLeftInvariant] in
theorem integrable_measurement (X : Matrix (n × n) (n × n) ℂ) :
    Integrable (measurement X) μ := by
  exact (integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (integrable_unitary_entry_product μ i.1 i.2 j.1 j.2).mul_const (X i j)))).const_mul _

theorem measurement_integral (X : Matrix (n × n) (n × n) ℂ) :
    (∫ U, measurement X U ∂μ) = Matrix.trace X := by
  have hn (i : n × n) : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i.1⟩))
  simp only [measurement, integral_const_mul]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (integrable_unitary_entry_product μ i.1 i.2 j.1 j.2).mul_const (X i j)))]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ =>
    (integrable_unitary_entry_product μ i.1 i.2 j.1 j.2).mul_const (X i j))]
  simp only [integral_mul_const, haar_entry_product, ← Prod.ext_iff]
  simp [hn i]

omit [μ.IsMulLeftInvariant] in
theorem integrable_measurement_product (X Y : Matrix (n × n) (n × n) ℂ) :
    Integrable (fun U => measurement X U * star (measurement Y U)) μ := by
  simp_rw [measurement_product_expansion]
  exact (integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ =>
      (integrable_fourth μ _ _ _ _ _ _ _ _).mul_const (X i j * star (Y k l))))))).const_mul _

omit [μ.IsMulLeftInvariant] in
theorem measurement_product_integral (X Y : Matrix (n × n) (n × n) ℂ) :
    (∫ U, measurement X U * star (measurement Y U) ∂μ) =
      (Fintype.card n : ℂ) ^ 2 * contract
        (fun i j k l => fourth μ i.1 i.2 l.1 l.2 j.1 j.2 k.1 k.2) X Y := by
  simp_rw [measurement_product_expansion]
  rw [integral_const_mul]
  congr 1
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ =>
      (integrable_fourth μ _ _ _ _ _ _ _ _).mul_const (X i j * star (Y k l))))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ =>
    integrable_finset_sum _ (fun l _ =>
      (integrable_fourth μ _ _ _ _ _ _ _ _).mul_const (X i j * star (Y k l)))))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ =>
    (integrable_fourth μ _ _ _ _ _ _ _ _).mul_const (X i j * star (Y k l))))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finset_sum _ (fun l _ =>
    (integrable_fourth μ _ _ _ _ _ _ _ _).mul_const (X i j * star (Y k l)))]
  apply Finset.sum_congr rfl
  intro l _
  exact integral_mul_const _ _

theorem raw_covariance (hn : 2 ≤ Fintype.card n)
    (X Y : Matrix (n × n) (n × n) ℂ) :
    (∫ U, measurement X U * star (measurement Y U) ∂μ) =
      ((Fintype.card n : ℂ) ^ 2 *
          (Matrix.trace X * star (Matrix.trace Y) + hsPair X Y) -
        (Fintype.card n : ℂ) *
          (hsPair (leftTrace X) (leftTrace Y) + hsPair (rightTrace X) (rightTrace Y))) /
        ((Fintype.card n : ℂ) ^ 2 - 1) := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card n ≠ 0)
  have hden : (Fintype.card n : ℂ) ^ 2 - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (by nlinarith : (Fintype.card n) ^ 2 ≠ 1)
  rw [measurement_product_integral]
  have heq : (fun i j k l => fourth μ i.1 i.2 l.1 l.2 j.1 j.2 k.1 k.2) =
      fun i j k l =>
        ((Fintype.card n : ℂ) * (traceKernel i j k l + hsKernel i j k l) -
          leftKernel i j k l - rightKernel i j k l) /
          ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1)) := by
    funext i j k l
    exact entry_moment_kernel μ hn i j k l
  rw [heq, contract_div, contract_sub, contract_sub, contract_scale, contract_add,
    contract_trace, contract_hs, contract_left, contract_right]
  field_simp
  ring

omit [μ.IsMulLeftInvariant] in
theorem integrable_centered_product (X Y : Matrix (n × n) (n × n) ℂ) :
    Integrable (fun U => centered X U * star (centered Y U)) μ := by
  have hY : Integrable (fun U => star (measurement Y U)) μ := by
    exact (@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr (integrable_measurement μ Y)
  have heq : (fun U => centered X U * star (centered Y U)) = fun U =>
      measurement X U * star (measurement Y U) - measurement X U * star (Matrix.trace Y) -
        Matrix.trace X * star (measurement Y U) + Matrix.trace X * star (Matrix.trace Y) := by
    funext U
    simp only [centered, star_sub]
    ring
  rw [heq]
  exact (((integrable_measurement_product μ X Y).sub
    ((integrable_measurement μ X).mul_const _)).sub (hY.const_mul _)).add (integrable_const _)

/-- The centered covariance is obtained from the actual Haar fourth moment
and all four explicitly proved matrix contractions, for arbitrary complex
matrices rather than only Hermitian inputs. -/
theorem centered_covariance (hn : 2 ≤ Fintype.card n)
    (X Y : Matrix (n × n) (n × n) ℂ) :
    (∫ U, centered X U * star (centered Y U) ∂μ) =
      ((Fintype.card n : ℂ) ^ 2 * hsPair X Y -
        (Fintype.card n : ℂ) *
          (hsPair (leftTrace X) (leftTrace Y) + hsPair (rightTrace X) (rightTrace Y)) +
        Matrix.trace X * star (Matrix.trace Y)) /
        ((Fintype.card n : ℂ) ^ 2 - 1) := by
  have hden : (Fintype.card n : ℂ) ^ 2 - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (by nlinarith : (Fintype.card n) ^ 2 ≠ 1)
  have hX := integrable_measurement μ X
  have hY : Integrable (fun U => star (measurement Y U)) μ := by
    exact (@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr (integrable_measurement μ Y)
  have hXY := integrable_measurement_product μ X Y
  have heq : (fun U => centered X U * star (centered Y U)) = fun U =>
      measurement X U * star (measurement Y U) - measurement X U * star (Matrix.trace Y) -
        Matrix.trace X * star (measurement Y U) + Matrix.trace X * star (Matrix.trace Y) := by
    funext U
    simp only [centered, star_sub]
    ring
  have hadd := integral_add
    ((hXY.sub (hX.mul_const (star (Matrix.trace Y)))).sub (hY.const_mul (Matrix.trace X)))
      (integrable_const (Matrix.trace X * star (Matrix.trace Y)))
  have hs₂ := integral_sub (hXY.sub (hX.mul_const (star (Matrix.trace Y))))
      (hY.const_mul (Matrix.trace X))
  have hs₁ := integral_sub hXY (hX.mul_const (star (Matrix.trace Y)))
  simp only [Pi.sub_apply] at hadd hs₂ hs₁
  rw [heq, hadd, hs₂, hs₁, raw_covariance μ hn]
  simp only [integral_mul_const, integral_const_mul, integral_const, measureReal_univ_eq_one,
    one_smul, Complex.star_def, integral_conj, measurement_integral]
  field_simp
  ring

end Haar

theorem hsPair_self {m k : Type*} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    hsPair X X = (hsSq X : ℂ) := by
  simp only [hsPair, hsSq, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

theorem hsSq_nonneg {m k : Type*} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    0 ≤ hsSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq n] in
theorem normSq_sum_le (z : n → ℂ) :
    Complex.normSq (∑ i, z i) ≤ (Fintype.card n : ℝ) * ∑ i, Complex.normSq (z i) := by
  have hr := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun _ : n => 1) (fun i => (z i).re)
  have hi := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun _ : n => 1) (fun i => (z i).im)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hr hi
  simp only [Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Finset.sum_add_distrib, ← pow_two]
  nlinarith

omit [DecidableEq n] in
theorem trace_normSq_le (X : Matrix n n ℂ) :
    Complex.normSq (Matrix.trace X) ≤ (Fintype.card n : ℝ) * hsSq X := by
  have hd : (∑ i, Complex.normSq (X i i)) ≤ hsSq X := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (X i j)) (Finset.mem_univ i)
  exact (normSq_sum_le (fun i => X i i)).trans
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

omit [DecidableEq n] in
theorem leftTrace_trace (X : Matrix (n × n) (n × n) ℂ) :
    Matrix.trace (leftTrace X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag_apply, leftTrace, Fintype.sum_prod_type]
  exact Finset.sum_comm

noncomputable def sharpWitness (a c : n) : Matrix (n × n) (n × n) ℂ :=
  fun i j => if i = (a, a) ∧ j = (c, c) then 1 else 0

theorem sharpWitness_hsSq (a c : n) : hsSq (sharpWitness a c) = 1 := by
  simp [hsSq, sharpWitness, apply_ite, ite_and]

theorem sharpWitness_leftTrace (a c : n) (hac : a ≠ c) :
    leftTrace (sharpWitness a c) = 0 := by
  ext b d
  change (∑ k, sharpWitness a c (k, b) (k, d)) = 0
  apply Finset.sum_eq_zero
  intro k _
  have hfalse : ¬((k, b) = (a, a) ∧ (k, d) = (c, c)) := by
    rintro ⟨h₁, h₂⟩
    exact hac ((congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂))
  simp only [sharpWitness, if_neg hfalse]

theorem sharpWitness_rightTrace (a c : n) (hac : a ≠ c) :
    rightTrace (sharpWitness a c) = 0 := by
  ext b d
  change (∑ k, sharpWitness a c (b, k) (d, k)) = 0
  apply Finset.sum_eq_zero
  intro k _
  have hfalse : ¬((b, k) = (a, a) ∧ (d, k) = (c, c)) := by
    rintro ⟨h₁, h₂⟩
    exact hac ((congrArg Prod.snd h₁).symm.trans (congrArg Prod.snd h₂))
  simp only [sharpWitness, if_neg hfalse]

theorem sharpWitness_trace (a c : n) (hac : a ≠ c) :
    Matrix.trace (sharpWitness a c) = 0 := by
  rw [← leftTrace_trace, sharpWitness_leftTrace a c hac]
  simp

section Haar

variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

theorem centered_covariance_sq (hn : 2 ≤ Fintype.card n)
    (X : Matrix (n × n) (n × n) ℂ) :
    (∫ U, Complex.normSq (centered X U) ∂μ) =
      ((Fintype.card n : ℝ) ^ 2 * hsSq X -
        (Fintype.card n : ℝ) * (hsSq (leftTrace X) + hsSq (rightTrace X)) +
        Complex.normSq (Matrix.trace X)) / ((Fintype.card n : ℝ) ^ 2 - 1) := by
  have hi := centered_covariance μ hn X X
  simp only [hsPair_self, Complex.star_def, Complex.mul_conj, integral_complex_ofReal] at hi
  exact_mod_cast hi

omit [μ.IsMulLeftInvariant] in
theorem integrable_centered_normSq (X : Matrix (n × n) (n × n) ℂ) :
    Integrable (fun U => Complex.normSq (centered X U)) μ := by
  have h := (integrable_centered_product μ X X).re
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using h

/-- The exact uniform local Hilbert--Schmidt bound. The trace Cauchy--Schwarz
estimate suffices; no abstract sector decomposition or norm hypothesis is
needed. Sharpness is supplied by a concrete matrix unit below. -/
theorem centered_hs_bound (hn : 2 ≤ Fintype.card n)
    (X : Matrix (n × n) (n × n) ℂ) :
    (∫ U, Complex.normSq (centered X U) ∂μ) ≤
      ((Fintype.card n : ℝ) ^ 2 / ((Fintype.card n : ℝ) ^ 2 - 1)) * hsSq X := by
  have hN : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hden : 0 < (Fintype.card n : ℝ) ^ 2 - 1 := by nlinarith
  have ht := trace_normSq_le (leftTrace X)
  rw [leftTrace_trace] at ht
  have hr := hsSq_nonneg (rightTrace X)
  rw [centered_covariance_sq μ hn]
  apply (div_le_iff₀ hden).2
  field_simp
  nlinarith

/-- A concrete matrix unit attains the bound, proving the exact best squared
HS-to-L² constant rather than just an upper bound. -/
theorem centered_hs_sharp (hn : 2 ≤ Fintype.card n) :
    ∃ X : Matrix (n × n) (n × n) ℂ,
      hsSq X = 1 ∧
      (∫ U, Complex.normSq (centered X U) ∂μ) =
        (Fintype.card n : ℝ) ^ 2 / ((Fintype.card n : ℝ) ^ 2 - 1) := by
  obtain ⟨a, c, hac⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card n)
  refine ⟨sharpWitness a c, sharpWitness_hsSq a c, ?_⟩
  rw [centered_covariance_sq μ hn, sharpWitness_hsSq,
    sharpWitness_leftTrace a c hac, sharpWitness_rightTrace a c hac,
    sharpWitness_trace a c hac]
  simp [hsSq]

theorem centered_hs_constant_iff (hn : 2 ≤ Fintype.card n) (C : ℝ) :
    (∀ X : Matrix (n × n) (n × n) ℂ,
      (∫ U, Complex.normSq (centered X U) ∂μ) ≤ C * hsSq X) ↔
      (Fintype.card n : ℝ) ^ 2 / ((Fintype.card n : ℝ) ^ 2 - 1) ≤ C := by
  constructor
  · intro h
    obtain ⟨X, hX, heq⟩ := centered_hs_sharp μ hn
    have hi := h X
    simpa only [heq, hX, mul_one] using hi
  · intro h X
    exact (centered_hs_bound μ hn X).trans (mul_le_mul_of_nonneg_right h (hsSq_nonneg X))

/-- The unsquared induced-norm estimate, with the manuscript's exact γ. -/
theorem centered_hs_norm_bound (hn : 2 ≤ Fintype.card n)
    (X : Matrix (n × n) (n × n) ℂ) :
    Real.sqrt (∫ U, Complex.normSq (centered X U) ∂μ) ≤
      ((Fintype.card n : ℝ) / Real.sqrt ((Fintype.card n : ℝ) ^ 2 - 1)) *
        Real.sqrt (hsSq X) := by
  have hnR : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have hden : 0 ≤ (Fintype.card n : ℝ) ^ 2 - 1 := by nlinarith
  calc
    _ ≤ Real.sqrt (((Fintype.card n : ℝ) ^ 2 /
        ((Fintype.card n : ℝ) ^ 2 - 1)) * hsSq X) :=
      Real.sqrt_le_sqrt (centered_hs_bound μ hn X)
    _ = _ := by
      rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) hden),
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Characterizes the actual norm constant directly in unsquared norms,
using the explicit attaining input rather than an abstract spectral claim. -/
theorem centered_hs_norm_constant_iff (hn : 2 ≤ Fintype.card n) (C : ℝ) :
    (∀ X : Matrix (n × n) (n × n) ℂ,
      Real.sqrt (∫ U, Complex.normSq (centered X U) ∂μ) ≤ C * Real.sqrt (hsSq X)) ↔
      (Fintype.card n : ℝ) / Real.sqrt ((Fintype.card n : ℝ) ^ 2 - 1) ≤ C := by
  constructor
  · intro h
    obtain ⟨X, hX, heq⟩ := centered_hs_sharp μ hn
    have hi := h X
    rw [heq, hX, Real.sqrt_one, mul_one,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at hi
    exact hi
  · intro h X
    exact (centered_hs_norm_bound μ hn X).trans
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

end Haar

/-- Identification with the manuscript's actual rank-one Choi effect,
including its q⁴ normalization and the conjugated Choi vector. -/
theorem measurement_eq_choiEffect {q : ℕ} (hq : 0 < q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ)
    (U : Matrix.unitaryGroup (Pair q) ℂ) :
    measurement X U = Matrix.trace (choiEffect U.val * X) := by
  simp only [measurement, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    choiEffect_entry hq, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def centeredChoi {q : ℕ}
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ)
    (U : Matrix.unitaryGroup (Pair q) ℂ) : ℂ :=
  Matrix.trace (choiEffect U.val * X) - Matrix.trace X

theorem centeredChoi_eq {q : ℕ} (hq : 0 < q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) :
    centeredChoi X = centered X := by
  funext U
  exact congrArg (fun z => z - Matrix.trace X) (measurement_eq_choiEffect hq X U).symm

section ActualChoi

variable {q : ℕ}
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]

/-- Integrability of the actual centered Choi outcome squared modulus. -/
theorem integrable_centeredChoi_normSq (hq : 0 < q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) :
    Integrable (fun U => Complex.normSq (centeredChoi X U)) μ := by
  rw [centeredChoi_eq hq]
  exact integrable_centered_normSq μ X

variable [μ.IsMulLeftInvariant]

theorem centeredChoi_covariance_sq (hq : 2 ≤ q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) :
    (∫ U, Complex.normSq (centeredChoi X U) ∂μ) =
      ((q : ℝ) ^ 4 * hsSq X - (q : ℝ) ^ 2 *
        (hsSq (leftTrace X) + hsSq (rightTrace X)) +
        Complex.normSq (Matrix.trace X)) / ((q : ℝ) ^ 4 - 1) := by
  have hn : 2 ≤ Fintype.card (Pair q) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  rw [centeredChoi_eq (by omega : 0 < q), centered_covariance_sq μ hn]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

/-- This is the manuscript's local estimate with γ²=q⁴/(q⁴−1), on the
actual centered rank-one Choi measurement. -/
theorem centeredChoi_hs_bound (hq : 2 ≤ q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) :
    (∫ U, Complex.normSq (centeredChoi X U) ∂μ) ≤
      ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) * hsSq X := by
  have hn : 2 ≤ Fintype.card (Pair q) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  rw [centeredChoi_eq (by omega : 0 < q)]
  convert centered_hs_bound μ hn X using 1
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  ring

/-- The physical Choi measurement has the exact local norm factor
γ=q²/sqrt(q⁴−1), with both norms written in their defining integral/sum form. -/
theorem centeredChoi_hs_norm_bound (hq : 2 ≤ q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) :
    Real.sqrt (∫ U, Complex.normSq (centeredChoi X U) ∂μ) ≤
      ((q : ℝ) ^ 2 / Real.sqrt ((q : ℝ) ^ 4 - 1)) * Real.sqrt (hsSq X) := by
  have hn : 2 ≤ Fintype.card (Pair q) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  rw [centeredChoi_eq (by omega : 0 < q)]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    ← pow_two, Nat.cast_pow, ← pow_mul, Nat.reduceMul] using centered_hs_norm_bound μ hn X

end ActualChoi

end Research.ChoiHilbertNorm
