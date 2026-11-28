import Research.InstrumentTree
import Research.ScheduleSelection
import Research.EncodedInput

/-!
# One encoder for all prefixes of actual finite instrument trees

This joins the matrix-derived Born process to the continuous schedule
selection theorem. Kraus completeness supplies prefix monotonicity, while
product integrability and the terminal average budget supply one fixed
encoder. The norm representation and the channel-error conversion remain
explicit application inputs.
-/

namespace Research.QuantumPrefix

open MeasureTheory BornConservation InstrumentTree ScheduleSelection

open scoped BigOperators Matrix

/-- A single normalized input encoding controls all prefixes and every error
in a finite family under one fixed physical instrument policy per schedule.
The selected encoding cannot depend on the realized schedule or record.

The average terminal budget, integrability, norm representation, and
conversion of each channel error to reference deviation are explicit inputs.
No stochastic barycenter or prefix monotonicity is assumed. -/
theorem exists_fixed_encoder_all_prefixes
    {A Q : ℕ → Type*} {R V X ι E : Type*}
    [∀ n, Fintype (A n)] [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)]
    [Fintype R] [Fintype ι] [MeasurableSpace V] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure V} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (C : V → Matrix R (Q 0) ℂ) (K : X → Instrument A Q)
    (L : Matrix R R ℂ →ₗ[ℝ] E) (c : E) (H : ℕ)
    {f : ι → V → X → ℕ → ℝ} {factor : ι → ℝ} {ε : ℝ}
    (hC : ∀ v, bornWeight (C v) = 1)
    (hcomplete : ∀ x n, n < H → CompleteAt (K x) n)
    (hfactor : ∀ i, 0 ≤ factor i)
    (hterminal : Integrable
      (fun z : V × X => meanNormDeviation (C z.1) (K z.2) L c H) (ν.prod μ))
    (hf : ∀ i t, t ≤ H →
      Integrable (fun z : V × X => f i z.1 z.2 t) (ν.prod μ))
    (hbudget :
      (∫ z : V × X, meanNormDeviation (C z.1) (K z.2) L c H ∂ν.prod μ) ≤ ε)
    (herror : ∀ i v x t, t ≤ H →
      f i v x t ≤ factor i * meanNormDeviation (C v) (K x) L c t) :
    ∃ v : V,
      (∀ x t, t ≤ H →
        (∀ h : History A t, 0 ≤ bornWeight (amplitude (C v) (K x) t h)) ∧
        (∑ h : History A t, bornWeight (amplitude (C v) (K x) t h)) = 1) ∧
      Integrable (fun x => meanNormDeviation (C v) (K x) L c H) μ ∧
      (∫ x, meanNormDeviation (C v) (K x) L c H ∂μ) ≤ ε ∧
      ∀ i, Integrable (fun x => prefixMax H (f i v x)) μ ∧
        (∫ x, prefixMax H (f i v x) ∂μ) ≤ factor i * ε := by
  have hpoint : ∀ i v x t, t ≤ H →
      f i v x t ≤ factor i * meanNormDeviation (C v) (K x) L c H := by
    intro i v x t ht
    exact (herror i v x t ht).trans (mul_le_mul_of_nonneg_left
      (all_prefix_meanNormDeviation (C v) (K x) L c (hcomplete x) ht) (hfactor i))
  obtain ⟨v, hvInt, hvBudget, hvErrors⟩ :=
    exists_single_encoder_for_prefix_family hfactor hterminal hf hbudget hpoint
  refine ⟨v, ?_, hvInt, hvBudget, hvErrors⟩
  intro x t ht
  exact tree_probability (C v) (K x) t
    (fun n hn => hcomplete x n (Nat.lt_of_lt_of_le hn ht)) (hC v)

/-- The actual Born-record mean deviation for an isometrically encoded Bell
input, with the image of the maximally mixed reference as its center. -/
noncomputable def codeDeviation
    {A Q : ℕ → Type*} {d : ℕ} {E : Type*}
    [∀ n, Fintype (A n)] [∀ n, Fintype (Q n)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (encode : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q)
    (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] E) (t : ℕ) : ℝ :=
  meanNormDeviation (EncodedInput.encodedInput encode) K L
    (L ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))) t

/-- The combined statement for actual isometric encoders. Normalization and
the uniform reference are derived from the encoded Bell coefficients. The
same selected isometry serves the entire finite horizon and every error
metric in the finite family, under the explicit terminal-budget and
error-conversion hypotheses. -/
theorem exists_isometric_encoder_all_prefixes
    {A Q : ℕ → Type*} {V X ι E : Type*} {d : ℕ}
    [∀ n, Fintype (A n)] [∀ n, Fintype (Q n)] [∀ n, DecidableEq (Q n)]
    [Fintype ι] [MeasurableSpace V] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure V} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hd : 0 < d) (encode : V → Matrix (Q 0) (Fin d) ℂ)
    (hencode : ∀ v, (encode v)ᴴ * encode v = 1)
    (K : X → Instrument A Q) (L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] E) (H : ℕ)
    {f : ι → V → X → ℕ → ℝ} {factor : ι → ℝ} {ε : ℝ}
    (hcomplete : ∀ x n, n < H → CompleteAt (K x) n)
    (hfactor : ∀ i, 0 ≤ factor i)
    (hterminal : Integrable
      (fun z : V × X => codeDeviation (encode z.1) (K z.2) L H) (ν.prod μ))
    (hf : ∀ i t, t ≤ H →
      Integrable (fun z : V × X => f i z.1 z.2 t) (ν.prod μ))
    (hbudget :
      (∫ z : V × X, codeDeviation (encode z.1) (K z.2) L H ∂ν.prod μ) ≤ ε)
    (herror : ∀ i v x t, t ≤ H →
      f i v x t ≤ factor i * codeDeviation (encode v) (K x) L t) :
    ∃ v : V,
      (encode v)ᴴ * encode v = 1 ∧
      normalizedReference (EncodedInput.encodedInput (encode v)) =
        (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      (∀ x t, t ≤ H →
        (∀ h : History A t, 0 ≤ bornWeight
          (amplitude (EncodedInput.encodedInput (encode v)) (K x) t h)) ∧
        (∑ h : History A t, bornWeight
          (amplitude (EncodedInput.encodedInput (encode v)) (K x) t h)) = 1) ∧
      Integrable (fun x => codeDeviation (encode v) (K x) L H) μ ∧
      (∫ x, codeDeviation (encode v) (K x) L H ∂μ) ≤ ε ∧
      ∀ i, Integrable (fun x => prefixMax H (f i v x)) μ ∧
        (∫ x, prefixMax H (f i v x) ∂μ) ≤ factor i * ε := by
  obtain ⟨v, hvProb, hvInt, hvBudget, hvErrors⟩ :=
    exists_fixed_encoder_all_prefixes (fun v => EncodedInput.encodedInput (encode v))
      K L (L ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))) H
      (fun v => EncodedInput.encodedInput_bornWeight hd (encode v) (hencode v))
      hcomplete hfactor hterminal hf hbudget herror
  exact ⟨v, hencode v,
    EncodedInput.encodedInput_normalizedReference hd (encode v) (hencode v),
    hvProb, hvInt, hvBudget, hvErrors⟩

end Research.QuantumPrefix
