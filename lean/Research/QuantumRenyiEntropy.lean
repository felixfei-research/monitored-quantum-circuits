import Research.QuantumOrderedSpectrum
import Research.QuantumFiniteEntropy

/-!
# Actual positive-order Renyi, von Neumann and min-entropies

The finite-order formula is evaluated on the genuine sorted eigenvalues of
the normalized physical marginal. The value at one is the Shannon/von
Neumann formula; the infinite-order value is the already proved min-entropy.
Measurability and uniform bounds are derived for every positive order.
-/

namespace Research.QuantumRenyiEntropy

open scoped BigOperators ENNReal
open MeasureTheory Research.QuantumCutCore Research.QuantumInstrumentTransfer
open Research.QuantumSpectralBorn Research.QuantumMinEntropy Research.QuantumOrderedSpectrum
open Research.QuantumFiniteEntropy

variable {R A : Type*} [Fintype R] [Fintype A] [DecidableEq A]

noncomputable def finiteEntropy (β : ℝ) (C : Matrix R A ℂ) : ℝ :=
  renyi (orderedEigenvalues C) β

/-- The usual positive Renyi spectrum, including index one and infinity. -/
noncomputable def entropy (β : ℝ≥0∞) (C : Matrix R A ℂ) : ℝ :=
  if β = ⊤ then minEntropy C else finiteEntropy β.toReal C

theorem finiteEntropy_at_one (C : Matrix R A ℂ) :
    finiteEntropy 1 C = -∑ i, orderedEigenvalues C i * Real.log (orderedEigenvalues C i) := by
  simp [finiteEntropy, renyi, shannon]

theorem entropy_at_one (C : Matrix R A ℂ) :
    entropy 1 C = -∑ i, orderedEigenvalues C i * Real.log (orderedEigenvalues C i) := by
  simp [entropy, finiteEntropy_at_one]

theorem entropy_at_top (C : Matrix R A ℂ) : entropy ⊤ C = minEntropy C := by simp [entropy]

theorem finiteEntropy_zero {β : ℝ} (hβ : 0 < β) (C : Matrix R A ℂ) (hC : hsSq C = 0) :
    finiteEntropy β C = 0 := by
  rw [finiteEntropy, orderedEigenvalues_zero C hC]
  simp [renyi, shannon, Real.zero_rpow hβ.ne']

theorem finiteEntropy_nonneg {β : ℝ} (hβ : 0 < β) (C : Matrix R A ℂ) :
    0 ≤ finiteEntropy β C := by
  by_cases hC : hsSq C = 0
  · rw [finiteEntropy_zero hβ C hC]
  · exact renyi_nonneg _ (orderedEigenvalues_nonneg C) (orderedEigenvalues_sum C hC) hβ

theorem finiteEntropy_le_log_card (hA : 0 < Fintype.card A) {β : ℝ} (hβ : 0 < β)
    (C : Matrix R A ℂ) : finiteEntropy β C ≤ Real.log (Fintype.card A) := by
  by_cases hC : hsSq C = 0
  · rw [finiteEntropy_zero hβ C hC]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card A from hA))
  · simpa only [Fintype.card_fin] using
      renyi_le_log_card _ (orderedEigenvalues_nonneg C) (orderedEigenvalues_sum C hC) hβ

/-- The actual finite-order quantum entropy dominates the actual greatest
eigenvalue entropy; the comparison is proved from its normalized spectrum. -/
theorem minEntropy_le_finiteEntropy (hA : 0 < Fintype.card A) {β : ℝ} (hβ : 0 < β)
    (C : Matrix R A ℂ) : minEntropy C ≤ finiteEntropy β C := by
  by_cases hC : hsSq C = 0
  · rw [finiteEntropy_zero hβ C hC]
    simp [minEntropy, conditionalSchmidtMass_eq, hC]
  · exact renyi_ge_min _ (orderedEigenvalues_nonneg C) (orderedEigenvalues_sum C hC)
      (conditional_top_one_pos hA C hC) (orderedEigenvalue_le_top_one C) hβ

theorem measurable_finiteEntropy {β : ℝ} (hβ : 0 < β) :
    Measurable (finiteEntropy (R := R) (A := A) β) := by
  have he (i : Fin (Fintype.card A)) : Measurable (fun C : Matrix R A ℂ => orderedEigenvalues C i) :=
    (measurable_pi_apply i).comp orderedEigenvalues_measurable
  unfold finiteEntropy renyi
  by_cases h : β = 1
  · simp only [if_pos h, shannon]
    exact (Finset.measurable_sum _ (fun i _ => (he i).mul (Real.measurable_log.comp (he i)))).neg
  · simp only [if_neg h]
    exact (Real.measurable_log.comp (Finset.measurable_sum _ (fun i _ =>
      (Real.continuous_rpow_const hβ.le).measurable.comp (he i)))).div_const _

theorem entropy_nonneg {β : ℝ≥0∞} (hβ : 0 < β) (C : Matrix R A ℂ) : 0 ≤ entropy β C := by
  by_cases ht : β = ⊤
  · rw [ht, entropy_at_top]
    exact minEntropy_nonneg C
  · rw [entropy, if_neg ht]
    exact finiteEntropy_nonneg (ENNReal.toReal_pos hβ.ne' ht) C

theorem entropy_le_log_card (hA : 0 < Fintype.card A) {β : ℝ≥0∞} (hβ : 0 < β)
    (C : Matrix R A ℂ) : entropy β C ≤ Real.log (Fintype.card A) := by
  by_cases ht : β = ⊤
  · rw [ht, entropy_at_top]
    exact minEntropy_le_log_card hA C
  · rw [entropy, if_neg ht]
    exact finiteEntropy_le_log_card hA (ENNReal.toReal_pos hβ.ne' ht) C

theorem minEntropy_le_entropy (hA : 0 < Fintype.card A) {β : ℝ≥0∞} (hβ : 0 < β)
    (C : Matrix R A ℂ) : minEntropy C ≤ entropy β C := by
  by_cases ht : β = ⊤
  · rw [ht, entropy_at_top]
  · rw [entropy, if_neg ht]
    exact minEntropy_le_finiteEntropy hA (ENNReal.toReal_pos hβ.ne' ht) C

theorem measurable_entropy {β : ℝ≥0∞} (hβ : 0 < β) :
    Measurable (entropy (R := R) (A := A) β) := by
  by_cases ht : β = ⊤
  · simpa only [entropy, ht, if_true] using (measurable_minEntropy (R := R) (A := A))
  · have he : entropy (R := R) (A := A) β = finiteEntropy β.toReal := by
      funext C
      exact if_neg ht
    rw [he]
    exact measurable_finiteEntropy (ENNReal.toReal_pos hβ.ne' ht)

variable {Ω : Type*} [MeasurableSpace Ω]

theorem entropy_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (hA : 0 < Fintype.card A) {β : ℝ≥0∞} (hβ : 0 < β)
    (C : Ω → Matrix R A ℂ) (hC : Measurable C) :
    Integrable (fun ω => entropy β (C ω)) μ := by
  apply (integrable_const (Real.log (Fintype.card A))).mono'
    ((measurable_entropy hβ).comp hC).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by
    change ‖entropy β (C ω)‖ ≤ Real.log (Fintype.card A)
    rw [Real.norm_of_nonneg (entropy_nonneg hβ _)]
    exact entropy_le_log_card hA hβ _)

theorem weighted_entropy_integrable (μ : Measure Ω)
    (hA : 0 < Fintype.card A) {β : ℝ≥0∞} (hβ : 0 < β)
    (C : Ω → Matrix R A ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) :
    Integrable (fun ω => hsSq (C ω) * entropy β (C ω)) μ := by
  have hm : Measurable (fun ω => hsSq (C ω) * entropy β (C ω)) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).mul ((measurable_entropy hβ).comp hC)
  apply (hMass.mul_const (Real.log (Fintype.card A))).mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (mul_nonneg (hsSq_nonneg _) (entropy_nonneg hβ _))]
  exact mul_le_mul_of_nonneg_left (entropy_le_log_card hA hβ _) (hsSq_nonneg _)

end Research.QuantumRenyiEntropy
