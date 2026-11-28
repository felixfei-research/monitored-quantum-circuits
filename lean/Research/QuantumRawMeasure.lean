import Research.QuantumRawInstrument
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Original mask and gate probability law

The mask measure is the finite independent site-time Bernoulli law already
used in the exact erasure calculation. Its total mass and every singleton
weight are derived. The encoder is sampled in a separate product factor.
-/

namespace Research.QuantumRawMeasure

open scoped BigOperators
open MeasureTheory
open Research.HaarChoiCore Research.BrickworkMasks Research.QuantumVertexRegister
open Research.TemporalCore

section FiniteMask

variable {I : Type*} [Fintype I] [DecidableEq I]
variable [MeasurableSpace (I → Bool)] [MeasurableSingletonClass (I → Bool)]

noncomputable def maskLaw (p : I → ℝ) : Measure (I → Bool) :=
  ∑ σ, ENNReal.ofReal (maskMass p σ) • Measure.dirac σ

instance maskLaw_finite (p : I → ℝ) : IsFiniteMeasure (maskLaw p) := by
  classical
  constructor
  simp [maskLaw, Measure.finset_sum_apply]

theorem maskLaw_singleton (p : I → ℝ) (σ : I → Bool) :
    maskLaw p {σ} = ENNReal.ofReal (maskMass p σ) := by
  classical
  simp [maskLaw, Measure.finset_sum_apply, Measure.smul_apply, Set.indicator_apply, eq_comm]

omit [MeasurableSingletonClass (I → Bool)] in
theorem maskLaw_probability (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbabilityMeasure (maskLaw p) := by
  classical
  constructor
  simp only [maskLaw, Measure.finset_sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => maskMass_nonneg p hp0 hp1 σ),
    maskMass_sum_one, ENNReal.ofReal_one]

theorem integral_maskLaw (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (f : (I → Bool) → ℝ) :
    ∫ σ, f σ ∂maskLaw p = ∑ σ, maskMass p σ * f σ := by
  classical
  rw [integral_fintype f Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro σ _
  rw [measureReal_def, maskLaw_singleton, ENNReal.toReal_ofReal (maskMass_nonneg p hp0 hp1 σ)]
  rfl

end FiniteMask

variable {n T q : ℕ}
variable [MeasurableSpace (Opportunity (2 * n) T → Bool)]
variable [MeasurableSingletonClass (Opportunity (2 * n) T → Bool)]
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]

noncomputable def rawScheduleLaw (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) (p : ℝ) :
    Measure ((Opportunity (2 * n) T → Bool) ×
      (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)) :=
  (maskLaw (fun _ => p)).prod (Measure.pi (fun _ : GateIndex n T => μ))

instance rawScheduleLaw_finite (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    [IsProbabilityMeasure μ] (p : ℝ) :
    IsFiniteMeasure (rawScheduleLaw (n := n) (T := T) μ p) := by
  unfold rawScheduleLaw
  infer_instance

omit [MeasurableSingletonClass (Opportunity (2 * n) T → Bool)] in
theorem rawScheduleLaw_probability (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (rawScheduleLaw (n := n) (T := T) μ p) := by
  letI := maskLaw_probability (fun _ : Opportunity (2 * n) T => p)
    (fun _ => hp0) (fun _ => hp1)
  unfold rawScheduleLaw
  infer_instance

theorem integral_rawScheduleLaw (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
    [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ((Opportunity (2 * n) T → Bool) ×
      (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)) → ℝ)
    (hf : Integrable f (rawScheduleLaw μ p)) :
    ∫ x, f x ∂rawScheduleLaw μ p =
      ∑ σ, maskMass (fun _ => p) σ *
        ∫ U, f (σ, U) ∂Measure.pi (fun _ : GateIndex n T => μ) := by
  rw [rawScheduleLaw, integral_prod f hf,
    integral_maskLaw (fun _ => p) (fun _ => hp0) (fun _ => hp1)]

/-- Product rearrangement preserving the independently chosen encoder and
all original site-time mask weights. The eventual application supplies all
integrability from bounded actual Born deviations. -/
theorem integral_encoder_rawSchedule {V : Type*} [MeasurableSpace V]
    (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : V × ((Opportunity (2 * n) T → Bool) ×
      (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)) → ℝ)
    (hf : Integrable f (ν.prod (rawScheduleLaw μ p)))
    (hσ : ∀ σ, Integrable (fun z :
      (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) × V => f (z.2, (σ, z.1)))
      ((Measure.pi (fun _ : GateIndex n T => μ)).prod ν)) :
    ∫ z, f z ∂ν.prod (rawScheduleLaw μ p) =
      ∑ σ, maskMass (fun _ => p) σ *
        ∫ z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) × V,
          f (z.2, (σ, z.1)) ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
  rw [integral_prod_symm f hf,
    integral_rawScheduleLaw μ hp0 hp1 _ hf.integral_prod_right]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_prod _ (hσ σ)]

end Research.QuantumRawMeasure
