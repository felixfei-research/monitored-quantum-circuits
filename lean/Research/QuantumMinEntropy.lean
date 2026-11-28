import Research.QuantumSpectralBorn
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Actual spectral min-entropy and its Born-average tangent inequality

The maximum eigenvalue is the proved top-one mass of the true normalized
physical marginal. Its positive lower bound on every nonzero branch gives
bounded entropy and all required integrability. The logarithm tangent
inequality replaces any external Jensen or spectral regularity premise.
-/

namespace Research.QuantumMinEntropy

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Research.QuantumCutCore Research.SpectralKyFan
open Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn

variable {R A : Type*} [Fintype R] [Fintype A] [DecidableEq A]

/-- The greatest actual eigenvalue dominates the average eigenvalue. -/
theorem trace_div_card_le_top_one (hA : 0 < Fintype.card A) (C : Matrix R A ℂ) :
    hsSq C / (Fintype.card A : ℝ) ≤ schmidtMass C 1 := by
  have h1 : 1 ≤ Fintype.card A := hA
  have hp := physicalMarginal_posSemidef C
  have hi (i : A) : hp.isHermitian.eigenvalues i ≤ schmidtMass C 1 := by
    have hh := subset_sum_le_topSum hp.isHermitian.eigenvalues 1 h1 {i} (by simp)
    simpa only [Finset.sum_singleton, schmidtMass, min_eq_left h1, kyFan] using hh
  apply (div_le_iff₀ (by exact_mod_cast hA : (0 : ℝ) < Fintype.card A)).mpr
  calc
    hsSq C = realTrace (physicalMarginal C) := (physicalMarginal_realTrace C).symm
    _ = ∑ i, hp.isHermitian.eigenvalues i := by
      simp [realTrace, hp.isHermitian.trace_eq_sum_eigenvalues]
    _ ≤ ∑ _i : A, schmidtMass C 1 := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by simp [mul_comm]

theorem conditional_top_one_lower (hA : 0 < Fintype.card A)
    (C : Matrix R A ℂ) (hC : hsSq C ≠ 0) :
    1 / (Fintype.card A : ℝ) ≤ conditionalSchmidtMass C 1 := by
  have hh := mul_le_mul_of_nonneg_left (trace_div_card_le_top_one hA C)
    (inv_nonneg.mpr (hsSq_nonneg C))
  rw [← conditionalSchmidtMass_eq] at hh
  have he : (hsSq C)⁻¹ * (hsSq C / (Fintype.card A : ℝ)) =
      1 / (Fintype.card A : ℝ) := by field_simp
  rwa [he] at hh

theorem conditional_top_one_pos (hA : 0 < Fintype.card A)
    (C : Matrix R A ℂ) (hC : hsSq C ≠ 0) : 0 < conditionalSchmidtMass C 1 :=
  lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast hA)) (conditional_top_one_lower hA C hC)

noncomputable def minEntropy (C : Matrix R A ℂ) : ℝ :=
  - Real.log (conditionalSchmidtMass C 1)

theorem minEntropy_nonneg (C : Matrix R A ℂ) : 0 ≤ minEntropy C := by
  exact neg_nonneg.mpr (Real.log_nonpos (conditionalSchmidtMass_nonneg C 1)
    (conditionalSchmidtMass_le_one C 1))

theorem minEntropy_le_log_card (hA : 0 < Fintype.card A) (C : Matrix R A ℂ) :
    minEntropy C ≤ Real.log (Fintype.card A) := by
  by_cases hC : hsSq C = 0
  · have hmax : conditionalSchmidtMass C 1 = 0 := by
      simp only [conditionalSchmidtMass_eq, hC, inv_zero, zero_mul]
    simp only [minEntropy, hmax, Real.log_zero, neg_zero]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card A from hA))
  · have hi := Real.log_le_log
      (one_div_pos.mpr (by exact_mod_cast hA : (0 : ℝ) < Fintype.card A))
      (conditional_top_one_lower hA C hC)
    rw [one_div, Real.log_inv] at hi
    dsimp only [minEntropy]
    linarith

theorem measurable_minEntropy : Measurable (minEntropy (R := R) (A := A)) :=
  (Real.measurable_log.comp (measurable_conditionalSchmidtMass 1)).neg

variable {Ω : Type*} [MeasurableSpace Ω]

theorem minEntropy_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (hA : 0 < Fintype.card A) (C : Ω → Matrix R A ℂ) (hC : Measurable C) :
    Integrable (fun ω => minEntropy (C ω)) μ := by
  apply (integrable_const (Real.log (Fintype.card A))).mono'
    (measurable_minEntropy.comp hC).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by
    change ‖minEntropy (C ω)‖ ≤ Real.log (Fintype.card A)
    rw [Real.norm_of_nonneg (minEntropy_nonneg _)]
    exact minEntropy_le_log_card hA _)

/-- Nonzero Born density forces a strictly positive largest eigenvalue.
The discarded set is proved null for the actual squared-amplitude law. -/
theorem conditional_top_one_pos_ae (μ : Measure Ω)
    (hA : 0 < Fintype.card A) (C : Ω → Matrix R A ℂ) (hC : Measurable C) :
    ∀ᵐ ω ∂coefficientBornMeasure μ C, 0 < conditionalSchmidtMass (C ω) 1 := by
  have hD : Measurable (fun ω => ENNReal.ofReal (hsSq (C ω))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).ennreal_ofReal
  rw [coefficientBornMeasure, ae_withDensity_iff hD]
  filter_upwards [] with ω hω
  apply conditional_top_one_pos hA
  intro hz
  exact hω (by rw [hz, ENNReal.ofReal_zero])

private theorem log_tangent (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    -Real.log δ + 1 - x / δ ≤ -Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hδ)
  rw [Real.log_div hx.ne' hδ.ne'] at h
  linarith

/-- The complete Born-average logarithm inequality with all spectral,
measurability, positivity and integrability obligations discharged. -/
theorem born_minEntropy_tangent (μ : Measure Ω)
    (hA : 0 < Fintype.card A) (C : Ω → Matrix R A ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ)
    (hmass : (∫ ω, hsSq (C ω) ∂μ) = 1) {δ : ℝ} (hδ : 0 < δ) :
    -Real.log δ + 1 -
        (∫ ω, conditionalSchmidtMass (C ω) 1 ∂coefficientBornMeasure μ C) / δ ≤
      ∫ ω, minEntropy (C ω) ∂coefficientBornMeasure μ C := by
  letI := coefficientBornMeasure_isProbability μ C hMass hmass
  have hmax := integrable_conditionalSchmidtMass_born μ C hC hMass 1
  have hS := minEntropy_integrable (coefficientBornMeasure μ C) hA C hC
  have ht := integral_mono_ae ((integrable_const (-Real.log δ + 1)).sub (hmax.div_const δ)) hS (by
    filter_upwards [conditional_top_one_pos_ae μ hA C hC] with ω hω
    exact log_tangent _ δ hω hδ)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (integrable_const _) (hmax.div_const δ), integral_div] at ht
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using ht

/-- A proved largest-eigenvalue expectation bound yields the actual
min-entropy lower bound, without an imported Jensen premise. -/
theorem born_minEntropy_lower (μ : Measure Ω)
    (hA : 0 < Fintype.card A) (C : Ω → Matrix R A ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ)
    (hmass : (∫ ω, hsSq (C ω) ∂μ) = 1) {δ : ℝ} (hδ : 0 < δ)
    (hmax : (∫ ω, conditionalSchmidtMass (C ω) 1 ∂coefficientBornMeasure μ C) ≤ δ) :
    -Real.log δ ≤ ∫ ω, minEntropy (C ω) ∂coefficientBornMeasure μ C := by
  have ht := born_minEntropy_tangent μ hA C hC hMass hmass hδ
  have he : (∫ ω, conditionalSchmidtMass (C ω) 1 ∂coefficientBornMeasure μ C) / δ ≤ 1 :=
    (div_le_one hδ).mpr hmax
  linarith

end Research.QuantumMinEntropy
