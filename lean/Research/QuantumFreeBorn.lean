import Research.QuantumHaarTensorization
import Research.QuantumGraphResource

/-!
# Free Haar--Choi outcomes retain exactly unit Born mass

The free maps are the actual Choi covectors acting on coefficients. Their
Born density is the squared coefficient norm. Exact local completeness is
integrated and then iterated over the genuine independent product measure.
-/

namespace Research.QuantumFreeBorn

open scoped BigOperators ENNReal Matrix
open MeasureTheory Research.QuantumCutCore Research.QuantumTensorization
open Research.HaarChoiCore

variable {q : ℕ}

noncomputable def braValue (v : Pair q × Pair q → ℂ)
    (U : Matrix.unitaryGroup (Pair q) ℂ) : ℂ :=
  ∑ a, choiBra U.val a.1 a.2 * v a

theorem braValue_normSq (hq : 0 < q) (v : Pair q × Pair q → ℂ)
    (U : Matrix.unitaryGroup (Pair q) ℂ) :
    Complex.normSq (braValue v U) =
      (Research.ChoiHilbertNorm.measurement (Matrix.vecMulVec v (star v)) U).re := by
  have h : ((Complex.normSq (braValue v U) : ℝ) : ℂ) =
      Research.ChoiHilbertNorm.measurement (Matrix.vecMulVec v (star v)) U := by
    rw [← Complex.mul_conj]
    simp only [braValue, choiBra_eq hq, Research.ChoiHilbertNorm.measurement,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      map_sum, map_mul, Complex.conj_natCast, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]

theorem integrable_braValue_normSq (hq : 0 < q) (v : Pair q × Pair q → ℂ) :
    Integrable (fun U => Complex.normSq (braValue v U)) μ := by
  simp_rw [braValue_normSq hq]
  exact (Research.ChoiHilbertNorm.integrable_measurement μ _).re

variable [μ.IsMulLeftInvariant]

theorem integral_braValue_normSq (hq : 0 < q) (v : Pair q × Pair q → ℂ) :
    (∫ U, Complex.normSq (braValue v U) ∂μ) = ∑ a, Complex.normSq (v a) := by
  simp_rw [braValue_normSq hq]
  calc
    _ = (∫ U, Research.ChoiHilbertNorm.measurement (Matrix.vecMulVec v (star v)) U ∂μ).re :=
      integral_re (Research.ChoiHilbertNorm.integrable_measurement μ (Matrix.vecMulVec v (star v)))
    _ = (Matrix.trace (Matrix.vecMulVec v (star v))).re :=
      congrArg Complex.re (Research.ChoiHilbertNorm.measurement_integral μ _)
    _ = _ := by
      simp [Matrix.trace, Matrix.vecMulVec_apply, Complex.mul_conj]

noncomputable def braAction {B D : Type} (A : Matrix ((Pair q × Pair q) × B) D ℂ)
    (U : Matrix.unitaryGroup (Pair q) ℂ) : Matrix B D ℂ :=
  fun b d => braValue (fun a => A (a, b) d) U

omit [μ.IsMulLeftInvariant] in
theorem integrable_braAction_hsSq {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) (A : Matrix ((Pair q × Pair q) × B) D ℂ) :
    Integrable (fun U => hsSq (braAction A U)) μ :=
  integrable_finset_sum _ (fun b _ => integrable_finset_sum _ (fun d _ =>
    integrable_braValue_normSq μ hq (fun a => A (a, b) d)))

theorem integral_braAction_hsSq {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) (A : Matrix ((Pair q × Pair q) × B) D ℂ) :
    (∫ U, hsSq (braAction A U) ∂μ) = hsSq A := by
  unfold hsSq Research.BornConservation.bornWeight braAction
  rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ (fun d _ =>
    integrable_braValue_normSq μ hq (fun a => A (a, b) d)))]
  simp_rw [integral_finset_sum _ (fun d _ => integrable_braValue_normSq μ hq _),
    integral_braValue_normSq μ hq]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [μ.IsMulLeftInvariant] in
theorem measurable_braAction_joint {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) :
    Measurable (fun p : Matrix ((Pair q × Pair q) × B) D ℂ ×
      Matrix.unitaryGroup (Pair q) ℂ => braAction p.1 p.2) := by
  apply measurable_pi_lambda
  intro b
  apply measurable_pi_lambda
  intro d
  unfold braAction braValue
  simp_rw [choiBra_eq hq]
  apply Finset.measurable_sum
  intro a _
  exact (measurable_const.mul
    ((continuous_unitary_entry a.1 a.2).measurable.comp measurable_snd)).mul
      ((measurable_pi_apply d).comp ((measurable_pi_apply (a, b)).comp measurable_fst))

noncomputable def freeOutput {B D : Type} (k : ℕ)
    (A : Matrix (Register (Pair q × Pair q) B k) D ℂ)
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) k) : Matrix B D ℂ :=
  match k with
  | 0 => A
  | k + 1 => freeOutput k (braAction A U.1) U.2

omit [μ.IsMulLeftInvariant] in
theorem measurable_freeOutput_joint {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) (k : ℕ) :
    Measurable (fun p : Matrix (Register (Pair q × Pair q) B k) D ℂ ×
      Samples (Matrix.unitaryGroup (Pair q) ℂ) k => freeOutput k p.1 p.2) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    exact ih.comp (((measurable_braAction_joint hq).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))

/-- Exact normalization on the full product Haar law; no output is discarded
and no normalization of the resulting density is a premise. -/
theorem freeOutput_lintegral_mass {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) (k : ℕ) (A : Matrix (Register (Pair q × Pair q) B k) D ℂ) :
    (∫⁻ U, ENNReal.ofReal (hsSq (freeOutput k A U)) ∂sampleMeasure μ k) =
      ENNReal.ofReal (hsSq A) := by
  induction k with
  | zero => simp [freeOutput, sampleMeasure]
  | succ k ih =>
    have hm : Measurable (fun U => ENNReal.ofReal (hsSq (freeOutput (k + 1) A U))) :=
      (measurable_hsSq.comp ((measurable_freeOutput_joint hq (k + 1)).comp
        (measurable_const.prodMk measurable_id))).ennreal_ofReal
    calc
      _ = ∫⁻ U, ∫⁻ V, ENNReal.ofReal (hsSq (freeOutput k (braAction A U) V))
          ∂sampleMeasure μ k ∂μ :=
        lintegral_prod (μ := μ) (ν := sampleMeasure μ k) _ hm.aemeasurable
      _ = ∫⁻ U, ENNReal.ofReal (hsSq (braAction A U)) ∂μ :=
        lintegral_congr (fun U => ih (braAction A U))
      _ = ENNReal.ofReal (hsSq A) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_braAction_hsSq μ hq A)
          (Filter.Eventually.of_forall (fun U => hsSq_nonneg _)), integral_braAction_hsSq μ hq]

theorem freeOutput_integrable_mass {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) (k : ℕ) (A : Matrix (Register (Pair q × Pair q) B k) D ℂ) :
    Integrable (fun U => hsSq (freeOutput k A U)) (sampleMeasure μ k) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_hsSq.comp ((measurable_freeOutput_joint hq k).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun U => hsSq_nonneg _))).mp
  change (∫⁻ U, ENNReal.ofReal (hsSq (freeOutput k A U)) ∂sampleMeasure μ k) ≠ ⊤
  rw [freeOutput_lintegral_mass μ hq]
  exact ENNReal.ofReal_ne_top

theorem freeOutput_integral_mass {B D : Type} [Fintype B] [Fintype D]
    (hq : 0 < q) (k : ℕ) (A : Matrix (Register (Pair q × Pair q) B k) D ℂ) :
    (∫ U, hsSq (freeOutput k A U) ∂sampleMeasure μ k) = hsSq A := by
  have h := freeOutput_lintegral_mass μ hq k A
  rw [← ofReal_integral_eq_lintegral_ofReal (freeOutput_integrable_mass μ hq k A)
    (Filter.Eventually.of_forall (fun U => hsSq_nonneg _))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun U => hsSq_nonneg _)) (hsSq_nonneg A)).mp h

/-- The free densities of the actual internal edge-product resource integrate
to one. Initial normalization is computed from the actual edge factors;
it is not an additional premise. The equivalence only specifies the finite
free-gate/spectator coordinate ordering. -/
theorem original_free_density_integral_one {E B : Type} [Fintype E] [DecidableEq E]
    [Fintype B] (hq : 0 < q) (labels : E → Option (Fin q))
    (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R]
    (k : ℕ) (e : Register (Pair q × Pair q) B k ≃
      (Research.QuantumGraphResource.Retained S R → Fin q)) :
    (∫ U, hsSq (freeOutput k
      ((Research.QuantumGraphResource.remainingCoefficients labels S R).submatrix e
        (Equiv.refl (Research.QuantumGraphResource.Traced S R → Fin q))) U)
          ∂sampleMeasure μ k) = 1 := by
  rw [freeOutput_integral_mass μ hq, Research.QuantumGraphResource.hsSq_reindex_rect]
  exact Research.QuantumGraphResource.remainingCoefficients_mass hq labels S R

end Research.QuantumFreeBorn
