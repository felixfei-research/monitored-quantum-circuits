import Research.QuantumTensorization
import Research.ChoiHilbertNorm
import Research.QuantumTraceNorm

/-!
# Actual multi-site centered Haar--Choi measurement

The scalar input in Hilbert-space tensorization is instantiated here by
Tr(F(U)X)−Tr(X), with the rank-one Choi effect already tied to the circuit.
The outcome law is the genuine product of independent Haar probabilities.
-/

namespace Research.QuantumHaarTensorization

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.QuantumCutCore Research.QuantumTensorization
open Research.HaarChoiCore
open Research.QuantumTraceNorm

variable {q : ℕ}

theorem continuous_centered_joint :
    Continuous (fun p : Mat (Pair q × Pair q) × Matrix.unitaryGroup (Pair q) ℂ =>
      Research.ChoiHilbertNorm.centered p.1 p.2) := by
  unfold Research.ChoiHilbertNorm.centered Research.ChoiHilbertNorm.measurement
  apply Continuous.sub
  · apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact (((continuous_unitary_entry i.1 i.2).comp continuous_snd).mul
      ((continuous_unitary_entry j.1 j.2).comp continuous_snd).star).mul
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
  · unfold Matrix.trace Matrix.diag
    fun_prop

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

theorem measurable_centeredChoi_joint (hq : 0 < q) :
    Measurable (fun p : Mat (Pair q × Pair q) × Matrix.unitaryGroup (Pair q) ℂ =>
      Research.ChoiHilbertNorm.centeredChoi p.1 p.2) := by
  simpa only [Research.ChoiHilbertNorm.centeredChoi_eq hq] using
    (continuous_centered_joint (q := q)).measurable

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] in
theorem centeredChoi_conjTranspose (X : Mat (Pair q × Pair q))
    (U : Matrix.unitaryGroup (Pair q) ℂ) :
    Research.ChoiHilbertNorm.centeredChoi X.conjTranspose U =
      star (Research.ChoiHilbertNorm.centeredChoi X U) := by
  unfold Research.ChoiHilbertNorm.centeredChoi
  rw [star_sub, ← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, (choiEffect_posSemidef U.val).isHermitian.eq,
    Matrix.trace_mul_comm]

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] in
private theorem gammaSq_nonneg (hq : 2 ≤ q) :
    0 ≤ (q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (2 : ℝ) ^ 4 ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqR 4
  apply div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
  nlinarith

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

theorem centeredChoi_with_spectator {B : Type} [Fintype B] (hq : 2 ≤ q)
    (X : Mat ((Pair q × Pair q) × B)) :
    (∫ U, hsSq (applyScalarMap Research.ChoiHilbertNorm.centeredChoi X U) ∂μ) ≤
      ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) * hsSq X := by
  apply scalar_bound_with_spectator μ Research.ChoiHilbertNorm.centeredChoi
  · exact Research.ChoiHilbertNorm.integrable_centeredChoi_normSq μ (by omega)
  · intro Z
    exact Research.ChoiHilbertNorm.centeredChoi_hs_bound μ hq Z

theorem centeredChoi_tensorEnergy_bound {B : Type} [Fintype B] (hq : 2 ≤ q)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) B k)) :
    tensorEnergy μ Research.ChoiHilbertNorm.centeredChoi k X ≤
      ENNReal.ofReal ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k *
        ENNReal.ofReal (hsSq X) := by
  apply tensorEnergy_bound
  · exact gammaSq_nonneg hq
  · exact Research.ChoiHilbertNorm.integrable_centeredChoi_normSq μ (by omega)
  · intro Z
    exact Research.ChoiHilbertNorm.centeredChoi_hs_bound μ hq Z

/-- Genuine product-Haar L² estimate for any finite number of selected gate
vertices and any finite quantum spectator. No norm estimate, independence
factorization, or higher moment is assumed in this statement. -/
theorem centeredChoi_product_hsSq_bound {B : Type} [Fintype B] (hq : 2 ≤ q)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) B k)) :
    (∫⁻ U, ENNReal.ofReal (hsSq (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U))
      ∂sampleMeasure μ k) ≤
      ENNReal.ofReal ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k *
        ENNReal.ofReal (hsSq X) := by
  rw [← tensorEnergy_eq_product_integral μ _ (measurable_centeredChoi_joint (by omega))]
  exact centeredChoi_tensorEnergy_bound μ hq k X

theorem integrable_centeredChoi_product_hsSq {B : Type} [Fintype B] (hq : 2 ≤ q)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) B k)) :
    Integrable (fun U => hsSq (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U))
      (sampleMeasure μ k) := by
  have hm : Measurable (fun U => hsSq
      (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U)) := measurable_hsSq.comp
    ((measurable_tensorOutput _ (measurable_centeredChoi_joint (q := q) (by omega)) k).comp
      (measurable_const.prodMk measurable_id))
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun U => hsSq_nonneg
      (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U)))).mp
  exact ne_of_lt ((centeredChoi_product_hsSq_bound μ hq k X).trans_lt (by finiteness))

theorem centeredChoi_product_integral_hsSq_bound {B : Type} [Fintype B] (hq : 2 ≤ q)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) B k)) :
    (∫ U, hsSq (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U)
      ∂sampleMeasure μ k) ≤
      ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k * hsSq X := by
  have h := centeredChoi_product_hsSq_bound μ hq k X
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_centeredChoi_product_hsSq μ hq k X)
    (Filter.Eventually.of_forall (fun U => hsSq_nonneg _))] at h
  rw [← ENNReal.ofReal_pow (gammaSq_nonneg hq),
    ← ENNReal.ofReal_mul (pow_nonneg (gammaSq_nonneg hq) k)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg (gammaSq_nonneg hq) k) (hsSq_nonneg X))).mp h

theorem integrable_centeredChoi_product_traceNorm {B : Type} [Fintype B] [DecidableEq B]
    (hq : 2 ≤ q) (k : ℕ) (X : Mat (Register (Pair q × Pair q) B k))
    (hX : X.IsHermitian) :
    Integrable (fun U => traceNorm (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U))
      (sampleMeasure μ k) := by
  apply integrable_traceNorm_of_hsSq
  · exact (measurable_tensorOutput _ (measurable_centeredChoi_joint (q := q) (by omega)) k).comp
      (measurable_const.prodMk measurable_id)
  · exact tensorOutput_isHermitian _ centeredChoi_conjTranspose k X hX
  · exact integrable_centeredChoi_product_hsSq μ hq k X

/-- End-to-end multi-site quantum norm estimate, with the actual centered
Choi effects, product Haar law, arbitrary quantum spectator, and the genuine
Schatten one-norm. All regularity and local norm inputs are proved. -/
theorem centeredChoi_product_traceNorm_bound {B : Type} [Fintype B] [DecidableEq B]
    (hq : 2 ≤ q) (k : ℕ) (X : Mat (Register (Pair q × Pair q) B k))
    (hX : X.IsHermitian) :
    (∫ U, traceNorm (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U)
      ∂sampleMeasure μ k) ≤
      Real.sqrt (Fintype.card B) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k * hsSq X) := by
  exact (integral_traceNorm_le_sqrt_card_mul_L2 (sampleMeasure μ k) _
    (integrable_centeredChoi_product_traceNorm μ hq k X hX)
    (integrable_centeredChoi_product_hsSq μ hq k X)).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (centeredChoi_product_integral_hsSq_bound μ hq k X))
        (Real.sqrt_nonneg _))

end Research.QuantumHaarTensorization
