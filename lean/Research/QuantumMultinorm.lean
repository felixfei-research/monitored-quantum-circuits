import Research.QuantumHaarTensorization
import Research.HaarCompression
import Research.QuantumGraphResource

/-!
# Multi-interface quantum norm with actual Haar terminal compression

This file joins the exact product-Haar centered gate measurement with the
normalized random coisometry instrument. The final estimate uses the genuine
trace norm, and all intermediate mean-square bounds and integrability are
derived from their actual finite coefficients.
-/

namespace Research.QuantumMultinorm

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.QuantumCutCore Research.QuantumTensorization
open Research.QuantumHaarTensorization Research.HaarChoiCore
open Kronecker

variable {q : ℕ} {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

noncomputable def interfaceOutput (P : Matrix m n ℂ) (k : ℕ)
    (X : Mat (Register (Pair q × Pair q) n k))
    (ω : Samples (Matrix.unitaryGroup (Pair q) ℂ) k × Matrix.unitaryGroup n ℂ) : Mat m :=
  Research.HaarCompression.haarCompression P
    (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X ω.1) ω.2

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]

theorem interfaceOutput_measurable (hq : 0 < q) (P : Matrix m n ℂ) (k : ℕ)
    (X : Mat (Register (Pair q × Pair q) n k)) : Measurable (interfaceOutput P k X) := by
  have hT : Measurable (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X) :=
    (measurable_tensorOutput _ (measurable_centeredChoi_joint hq) k).comp
      (measurable_const.prodMk measurable_id)
  have hC : Measurable (fun z : Mat n × Matrix.unitaryGroup n ℂ =>
      Research.HaarCompression.haarCompression P z.1 z.2) :=
    (Research.HaarCompression.continuous_haarCompression P).measurable
  have hg : Measurable (fun ω : Samples (Matrix.unitaryGroup (Pair q) ℂ) k ×
      Matrix.unitaryGroup n ℂ =>
      (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X ω.1, ω.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun z : Mat n × Matrix.unitaryGroup n ℂ =>
    Research.HaarCompression.haarCompression P z.1 z.2) ∘
      (fun ω : Samples (Matrix.unitaryGroup (Pair q) ℂ) k × Matrix.unitaryGroup n ℂ =>
        (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X ω.1, ω.2)))
  exact hC.comp hg

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)] in
theorem interfaceOutput_isHermitian (P : Matrix m n ℂ) (k : ℕ)
    (X : Mat (Register (Pair q × Pair q) n k)) (hX : X.IsHermitian)
    (ω : Samples (Matrix.unitaryGroup (Pair q) ℂ) k × Matrix.unitaryGroup n ℂ) :
    (interfaceOutput P k X ω).IsHermitian :=
  Research.HaarCompression.haarCompression_isHermitian P _
    (tensorOutput_isHermitian _ centeredChoi_conjTranspose k X hX ω.1) ω.2

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure ν]
variable [ν.IsMulLeftInvariant]

theorem interfaceOutput_lintegral_hsSq_bound (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) n k)) :
    (∫⁻ ω, ENNReal.ofReal (hsSq (interfaceOutput P k X ω)) ∂(sampleMeasure μ k).prod ν) ≤
      ENNReal.ofReal ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k * ENNReal.ofReal (hsSq X) := by
  have hmeas : Measurable (fun ω => ENNReal.ofReal (hsSq (interfaceOutput P k X ω))) :=
    (measurable_hsSq.comp (interfaceOutput_measurable (by omega) P k X)).ennreal_ofReal
  rw [lintegral_prod _ hmeas.aemeasurable]
  calc
    _ ≤ ∫⁻ U, ENNReal.ofReal
        (hsSq (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U)) ∂sampleMeasure μ k := by
      apply lintegral_mono
      intro U
      change (∫⁻ V, ENNReal.ofReal (hsSq
        (Research.HaarCompression.haarCompression P
          (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U) V)) ∂ν) ≤ _
      have hi : Integrable (fun V => hsSq (Research.HaarCompression.haarCompression P
          (tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U) V)) ν :=
        Research.HaarCompression.integrable_haarCompression_hsSq ν hm P hP _
      rw [← ofReal_integral_eq_lintegral_ofReal
        hi
          (Filter.Eventually.of_forall (fun V => hsSq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal
        (Research.HaarCompression.haarCompression_hs_bound ν hn hm hmn P hP _)
    _ ≤ _ := centeredChoi_product_hsSq_bound μ hq k X

theorem interfaceOutput_integrable_hsSq (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) n k)) :
    Integrable (fun ω => hsSq (interfaceOutput P k X ω)) ((sampleMeasure μ k).prod ν) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_hsSq.comp (interfaceOutput_measurable (by omega) P k X)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => hsSq_nonneg _))).mp
  exact ne_of_lt ((interfaceOutput_lintegral_hsSq_bound μ ν hq hn hm hmn P hP k X).trans_lt
    (by finiteness))

theorem interfaceOutput_integral_hsSq_bound (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) n k)) :
    (∫ ω, hsSq (interfaceOutput P k X ω) ∂(sampleMeasure μ k).prod ν) ≤
      ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k * hsSq X := by
  have h := interfaceOutput_lintegral_hsSq_bound μ ν hq hn hm hmn P hP k X
  rw [← ofReal_integral_eq_lintegral_ofReal
    (interfaceOutput_integrable_hsSq μ ν hq hn hm hmn P hP k X)
      (Filter.Eventually.of_forall (fun ω => hsSq_nonneg _))] at h
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (2 : ℝ) ^ 4 ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqR 4
  have hγ : 0 ≤ (q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by nlinarith)
  rw [← ENNReal.ofReal_pow hγ, ← ENNReal.ofReal_mul (pow_nonneg hγ k)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hγ k) (hsSq_nonneg X))).mp h

/-- The manuscript's quantum tensor norm estimate, including its actual
normalized Haar compression, before inserting the protected-cut purity. -/
theorem interfaceOutput_traceNorm_bound (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) n k)) (hX : X.IsHermitian) :
    (∫ ω, traceNorm (interfaceOutput P k X ω) ∂(sampleMeasure μ k).prod ν) ≤
      Real.sqrt (Fintype.card m) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k * hsSq X) := by
  have hHS := interfaceOutput_integrable_hsSq μ ν hq hn hm hmn P hP k X
  have hI := integrable_traceNorm_of_hsSq ((sampleMeasure μ k).prod ν) _
    (interfaceOutput_measurable (by omega) P k X) (interfaceOutput_isHermitian P k X hX) hHS
  exact (integral_traceNorm_le_sqrt_card_mul_L2 ((sampleMeasure μ k).prod ν) _ hI hHS).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (interfaceOutput_integral_hsSq_bound μ ν hq hn hm hmn P hP k X))
        (Real.sqrt_nonneg _))

/-- The full protected-cut quantum dependency chain: original Bell/product
edge coefficients, actual free-factor conditioning, explicit basis grouping,
independent centered Haar--Choi maps and normalized Haar compression. The
only branch condition is nonzero actual Born mass; purity and all norm
estimates are derived in the proof. -/
theorem original_interface_traceNorm_bound {E : Type} [Fintype E] [DecidableEq E]
    (hq : 2 ≤ q) (hn : 2 ≤ Fintype.card n)
    (hm : 0 < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1)
    (labels : E → Option (Fin q)) (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (o : E → Bool)
    (F : Research.QuantumGraphResource.Retained S R → Prop) [DecidablePred F]
    (K : ({j : Research.QuantumGraphResource.Retained S R // F j} → Fin q) → ℂ)
    (k : ℕ)
    (e : Register (Pair q × Pair q) n k ≃
      ((Research.QuantumGraphResource.Selected S → Fin q) ×
        ({j : Research.QuantumGraphResource.Retained S R // ¬ F j} → Fin q)))
    (hBorn : hsSq (Research.QuantumGraphResource.freeContraction
      (C := Research.QuantumGraphResource.Selected S) F K *
        Research.QuantumGraphResource.orientedCoefficients labels S R o) ≠ 0) :
    (∫ ω, traceNorm (interfaceOutput P k
      ((normalizedGram (Research.QuantumGraphResource.freeContraction
        (C := Research.QuantumGraphResource.Selected S) F K *
          Research.QuantumGraphResource.orientedCoefficients labels S R o)).submatrix e e) ω)
          ∂(sampleMeasure μ k).prod ν) ≤
      Real.sqrt (Fintype.card m) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k *
          ((q : ℝ)⁻¹ ^ survivingCutCount
            (fun j : Research.QuantumGraphResource.Selected S => labels j.val))) := by
  classical
  let A := Research.QuantumGraphResource.freeContraction
    (C := Research.QuantumGraphResource.Selected S) F K *
      Research.QuantumGraphResource.orientedCoefficients labels S R o
  have hH : ((normalizedGram A).submatrix e e).IsHermitian :=
    (normalizedGram_posSemidef A).isHermitian.submatrix e
  have hp : hsSq ((normalizedGram A).submatrix e e) ≤
      (q : ℝ)⁻¹ ^ survivingCutCount
        (fun j : Research.QuantumGraphResource.Selected S => labels j.val) := by
    rw [Research.QuantumGraphResource.hsSq_reindex]
    exact Research.QuantumGraphResource.original_free_conditional_purity
      (by omega) labels S R o F K hBorn
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (2 : ℝ) ^ 4 ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqR 4
  have hγ : 0 ≤ (q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1) :=
    div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by nlinarith)
  exact (interfaceOutput_traceNorm_bound μ ν hq hn hm hmn P hP k _ hH).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp (pow_nonneg hγ k)))
        (Real.sqrt_nonneg _))

end Research.QuantumMultinorm
