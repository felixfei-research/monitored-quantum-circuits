import Research.QuantumInstrumentTransfer
import Research.HaarBornMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual spectral observables under the physical Born law

Ky Fan regularity is derived from attained matrix effects and the genuine
trace norm. Homogeneity then identifies Born-weighted normalized spectral
masses with their homogeneous counterparts, including zero-density branches.
-/

namespace Research.QuantumSpectralBorn

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory Filter
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumRecoveryMatrix
open Research.SpectralKyFan Research.SpectralTransfer Research.QuantumInstrumentTransfer

section SpectralRegularity

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem realTrace_le_traceNorm (H : Mat n) (hH : H.IsHermitian) :
    realTrace H ≤ traceNorm H := by
  rw [traceNorm_eq_sum_abs_eigenvalues H hH]
  have ht : realTrace H = ∑ i, hH.eigenvalues i := by
    simp [realTrace, hH.trace_eq_sum_eigenvalues]
  rw [ht]
  exact Finset.sum_le_sum (fun i _ => le_abs_self _)

theorem kyFan_sub_le_traceNorm (ρ σ : Mat n) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan ρ hρ r hr - kyFan σ hσ r hr ≤ traceNorm (ρ - σ) := by
  obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect ρ hρ r hr
  have hσP := effect_le_kyFan σ hσ r hr P hP hP1 htr.le
  have hD := effect_trace_hermitian_bound (ρ - σ) (hρ.isHermitian.sub hσ.isHermitian) P hP hP1
  have ht := realTrace_le_traceNorm (ρ - σ) (hρ.isHermitian.sub hσ.isHermitian)
  have heq : realTrace (P * (ρ - σ)) = realTrace (P * ρ) - realTrace (P * σ) := by
    simp only [Matrix.mul_sub, realTrace, Matrix.trace_sub, Complex.sub_re]
  rw [heq, hvalue] at hD
  linarith

theorem abs_kyFan_sub_le_traceNorm (ρ σ : Mat n) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    |kyFan ρ hρ r hr - kyFan σ hσ r hr| ≤ traceNorm (ρ - σ) := by
  have h₁ := kyFan_sub_le_traceNorm ρ σ hρ hσ r hr
  have h₂ := kyFan_sub_le_traceNorm σ ρ hσ hρ r hr
  have heq : traceNorm (σ - ρ) = traceNorm (ρ - σ) := by
    rw [← neg_sub ρ σ, traceNorm_neg]
  rw [heq] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

/-- Every actual Ky Fan mass is continuous on positive matrices. No
continuity of a sorted eigenvalue list is assumed. -/
theorem continuous_kyFan {Ω : Type*} [TopologicalSpace Ω]
    (ρ : Ω → Mat n) (hcont : Continuous ρ) (hρ : ∀ ω, (ρ ω).PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    Continuous (fun ω => kyFan (ρ ω) (hρ ω) r hr) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun ω => traceNorm (ρ ω - ρ x)) :=
    continuous_traceNorm_hermitian _ (hcont.sub continuous_const)
      (fun ω => (hρ ω).isHermitian.sub (hρ x).isHermitian)
  have hz : Tendsto (fun ω => traceNorm (ρ ω - ρ x)) (nhds x) (nhds 0) := by
    simpa only [ContinuousAt, sub_self, traceNorm_zero] using (hc.continuousAt (x := x))
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun ω => ?_) hz
  simpa only [Real.norm_eq_abs] using abs_kyFan_sub_le_traceNorm (ρ ω) (ρ x) (hρ ω) (hρ x) r hr

theorem measurable_kyFan {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Ω → Mat n) (hmeas : Measurable ρ) (hρ : ∀ ω, (ρ ω).PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    Measurable (fun ω => kyFan (ρ ω) (hρ ω) r hr) := by
  have hc : Continuous (fun Z : {Z : Mat n // Z.PosSemidef} => kyFan Z.val Z.property r hr) :=
    continuous_kyFan (fun Z : {Z : Mat n // Z.PosSemidef} => Z.val)
      continuous_subtype_val (fun Z => Z.property) r hr
  have hsub : Measurable (fun ω => (⟨ρ ω, hρ ω⟩ : {Z : Mat n // Z.PosSemidef})) :=
    hmeas.subtype_mk
  change Measurable ((fun Z : {Z : Mat n // Z.PosSemidef} => kyFan Z.val Z.property r hr) ∘
    (fun ω => (⟨ρ ω, hρ ω⟩ : {Z : Mat n // Z.PosSemidef})))
  exact hc.measurable.comp hsub

/-- Actual positive homogeneity, derived in both directions from attained
effects. Singular and zero matrices need no separate spectral premise. -/
theorem kyFan_real_smul (c : ℝ) (hc : 0 ≤ c) (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan (c • ρ) (hρ.smul hc) r hr = c * kyFan ρ hρ r hr := by
  apply le_antisymm
  · obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect (c • ρ) (hρ.smul hc) r hr
    have hp := effect_le_kyFan ρ hρ r hr P hP hP1 htr.le
    rw [Matrix.mul_smul, realTrace_real_smul] at hvalue
    rw [← hvalue]
    exact mul_le_mul_of_nonneg_left hp hc
  · obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect ρ hρ r hr
    have hp := effect_le_kyFan (c • ρ) (hρ.smul hc) r hr P hP hP1 htr.le
    rwa [Matrix.mul_smul, realTrace_real_smul, hvalue] at hp

end SpectralRegularity

section NormalizedBorn

variable {R n : Type*} [Fintype R] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem normalizedPhysicalMarginal_posSemidef (C : Matrix R n ℂ) :
    (normalizedPhysicalMarginal C).PosSemidef :=
  (physicalMarginal_posSemidef C).smul (inv_nonneg.mpr (hsSq_nonneg C))

noncomputable def conditionalSchmidtMass (C : Matrix R n ℂ) (r : ℕ) : ℝ :=
  kyFan (normalizedPhysicalMarginal C) (normalizedPhysicalMarginal_posSemidef C)
    (min r (Fintype.card n)) (min_le_right _ _)

theorem schmidtMass_nonneg (C : Matrix R n ℂ) (r : ℕ) : 0 ≤ schmidtMass C r :=
  kyFan_nonneg _ _ _ _

theorem schmidtMass_le_hsSq (C : Matrix R n ℂ) (r : ℕ) : schmidtMass C r ≤ hsSq C := by
  exact (kyFan_le_trace _ _ _ _).trans_eq (physicalMarginal_realTrace C)

theorem conditionalSchmidtMass_nonneg (C : Matrix R n ℂ) (r : ℕ) :
    0 ≤ conditionalSchmidtMass C r := kyFan_nonneg _ _ _ _

theorem conditionalSchmidtMass_eq (C : Matrix R n ℂ) (r : ℕ) :
    conditionalSchmidtMass C r = (hsSq C)⁻¹ * schmidtMass C r := by
  exact kyFan_real_smul (hsSq C)⁻¹ (inv_nonneg.mpr (hsSq_nonneg C))
    (physicalMarginal C) (physicalMarginal_posSemidef C) _ _

/-- Born reconstruction of the actual spectral observable, without discarding
zero-probability trajectories or imposing a convention on their state. -/
theorem born_weight_conditionalSchmidtMass (C : Matrix R n ℂ) (r : ℕ) :
    hsSq C * conditionalSchmidtMass C r = schmidtMass C r := by
  rw [conditionalSchmidtMass_eq]
  by_cases h : hsSq C = 0
  · have hz : schmidtMass C r = 0 :=
      le_antisymm ((schmidtMass_le_hsSq C r).trans_eq h) (schmidtMass_nonneg C r)
    simp [h, hz]
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem conditionalSchmidtMass_le_one (C : Matrix R n ℂ) (r : ℕ) :
    conditionalSchmidtMass C r ≤ 1 := by
  rw [conditionalSchmidtMass_eq]
  have h := mul_le_mul_of_nonneg_left (schmidtMass_le_hsSq C r)
    (inv_nonneg.mpr (hsSq_nonneg C))
  by_cases hz : hsSq C = 0
  · simp [hz]
  · rwa [inv_mul_cancel₀ hz] at h

theorem continuous_schmidtMass (r : ℕ) :
    Continuous (fun C : Matrix R n ℂ => schmidtMass C r) := by
  exact continuous_kyFan _
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_transpose
    physicalMarginal_posSemidef _ _

theorem measurable_conditionalSchmidtMass (r : ℕ) :
    Measurable (fun C : Matrix R n ℂ => conditionalSchmidtMass C r) := by
  have hm : Measurable (fun C : Matrix R n ℂ => normalizedPhysicalMarginal C) :=
    Research.QuantumTensorization.measurable_hsSq.inv.smul
      (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_transpose.measurable
  exact measurable_kyFan _ hm normalizedPhysicalMarginal_posSemidef _ _

end NormalizedBorn

section BornMeasure

variable {Ω R n : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype n] [DecidableEq n]
variable (μ : Measure Ω) (C : Ω → Matrix R n ℂ)

/-- The original Born density on whatever circuit outcome base measure is
used. This definition is identified with the actual circuit law below. -/
noncomputable def coefficientBornMeasure : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (hsSq (C ω)))

omit [DecidableEq n] in
theorem coefficientBornMeasure_isProbability
    (hMass : Integrable (fun ω => hsSq (C ω)) μ)
    (hmass : (∫ ω, hsSq (C ω) ∂μ) = 1) :
    IsProbabilityMeasure (coefficientBornMeasure μ C) := by
  constructor
  rw [coefficientBornMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hMass (Filter.Eventually.of_forall (fun ω => hsSq_nonneg _)),
    hmass, ENNReal.ofReal_one]

theorem integrable_schmidtMass (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) (r : ℕ) :
    Integrable (fun ω => schmidtMass (C ω) r) μ := by
  apply hMass.mono' ((continuous_schmidtMass r).measurable.comp hC).aestronglyMeasurable
  filter_upwards [] with ω
  change ‖schmidtMass (C ω) r‖ ≤ hsSq (C ω)
  rw [Real.norm_of_nonneg (schmidtMass_nonneg _ _)]
  exact schmidtMass_le_hsSq _ _

theorem integral_conditionalSchmidtMass_born (hC : Measurable C) (r : ℕ) :
    (∫ ω, conditionalSchmidtMass (C ω) r ∂coefficientBornMeasure μ C) =
      ∫ ω, schmidtMass (C ω) r ∂μ := by
  have hD : Measurable (fun ω => ENNReal.ofReal (hsSq (C ω))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).ennreal_ofReal
  have hfinite : ∀ᵐ ω ∂μ, ENNReal.ofReal (hsSq (C ω)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [coefficientBornMeasure,
    integral_withDensity_eq_integral_toReal_smul (μ := μ) hD hfinite
      (fun ω => conditionalSchmidtMass (C ω) r)]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul, born_weight_conditionalSchmidtMass]

theorem integrable_conditionalSchmidtMass_born (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) (r : ℕ) :
    Integrable (fun ω => conditionalSchmidtMass (C ω) r) (coefficientBornMeasure μ C) := by
  have hD : Measurable (fun ω => ENNReal.ofReal (hsSq (C ω))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).ennreal_ofReal
  have hfinite : ∀ᵐ ω ∂μ, ENNReal.ofReal (hsSq (C ω)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  apply (integrable_withDensity_iff_integrable_smul' (μ := μ) hD hfinite).mpr
  simpa only [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul,
    born_weight_conditionalSchmidtMass] using integrable_schmidtMass μ C hC hMass r

end BornMeasure

section PhysicalCut

variable {R Q A B : Type*} [Fintype R] [Fintype Q] [Fintype A] [Fintype B]

/-- Repartition the actual physical amplitude at an actual subsystem cut.
The retained physical system is A; all other indices form its reference. -/
noncomputable def cutCoefficients (cut : Q ≃ A × B) (C : Matrix R Q ℂ) :
    Matrix (R × B) A ℂ := fun rb a => C rb.1 (cut.symm (a, rb.2))

theorem hsSq_cutCoefficients (cut : Q ≃ A × B) (C : Matrix R Q ℂ) :
    hsSq (cutCoefficients cut C) = hsSq C := by
  unfold hsSq Research.BornConservation.bornWeight cutCoefficients
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type] using cut.symm.sum_comp (fun q => Complex.normSq (C r q))

omit [Fintype R] [Fintype Q] [Fintype A] [Fintype B] in
theorem continuous_cutCoefficients (cut : Q ≃ A × B) : Continuous (cutCoefficients (R := R) cut) := by
  exact continuous_pi (fun rb => continuous_pi (fun a => continuous_apply_apply rb.1 (cut.symm (a, rb.2))))

omit [Fintype Q] [Fintype A] in
/-- The matrix observable is the genuine reduced physical density at the
chosen cut, computed by tracing precisely the complementary indices. -/
theorem physicalMarginal_cutCoefficients_entry (cut : Q ≃ A × B) (C : Matrix R Q ℂ)
    (a a' : A) :
    physicalMarginal (cutCoefficients cut C) a a' =
      ∑ r, ∑ b, C r (cut.symm (a, b)) * star (C r (cut.symm (a', b))) := by
  simp only [physicalMarginal, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, cutCoefficients]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  ring

end PhysicalCut

section AveragedCompression

variable {R n Ω : Type*} [Fintype R] [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
variable {d : ℕ} [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (ν : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

noncomputable def compressionError (P : Matrix (Fin d) n ℂ) (C : Matrix R n ℂ) : ℝ :=
  ∫ U, traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal C) U) ∂ν

omit [BorelSpace (Matrix.unitaryGroup n ℂ)] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem compressionError_nonneg (P : Matrix (Fin d) n ℂ) (C : Matrix R n ℂ) :
    0 ≤ compressionError ν P C := integral_nonneg (fun _ => traceNorm_nonneg _)

theorem compressionError_le_two_mass (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1) (C : Matrix R n ℂ) :
    compressionError ν P C ≤ 2 * hsSq C := by
  have hM := integrable_branch_mass ν C (haarKraus P) (integrable_haarKraus_gram ν P)
  have hi := integral_mono (integrable_haar_compression_trace_error ν hd C P) (hM.const_mul 2)
    (fun U => by
      rw [← centeredMarginal_haarKraus]
      exact centeredMarginal_traceNorm_le (by simpa using hd) _)
  rw [integral_const_mul, integral_branch_mass ν C (haarKraus P)
    (integrable_haarKraus_gram ν P) (haarKraus_complete ν hn (by simpa using hd) P hP)] at hi
  exact hi

omit [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem measurable_compression_trace_error (P : Matrix (Fin d) n ℂ)
    (C : Ω → Matrix R n ℂ) (hC : Measurable C) :
    Measurable (fun p : Ω × Matrix.unitaryGroup n ℂ =>
      traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal (C p.1)) p.2)) := by
  let Y : Matrix R n ℂ × Matrix.unitaryGroup n ℂ → Mat (Fin d) :=
    fun p => Research.HaarCompression.haarCompression P (physicalMarginal p.1) p.2
  have hY : Continuous Y := by
    unfold Y Research.HaarCompression.haarCompression Research.HaarCompression.compressed
      Research.HaarCompression.conjugated physicalMarginal
      Research.QuantumHSCompression.tracelessPart Matrix.trace Matrix.diag
    fun_prop
  have hH : ∀ p, (Y p).IsHermitian := fun p =>
    Research.HaarCompression.haarCompression_isHermitian P _
      (physicalMarginal_posSemidef p.1).isHermitian p.2
  have hT : Continuous (fun p => traceNorm (Y p)) := continuous_traceNorm_hermitian Y hY hH
  have hMap : Measurable (fun p : Ω × Matrix.unitaryGroup n ℂ => (C p.1, p.2)) :=
    (hC.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : Matrix R n ℂ × Matrix.unitaryGroup n ℂ => traceNorm (Y p)) ∘
    (fun p : Ω × Matrix.unitaryGroup n ℂ => (C p.1, p.2)))
  exact hT.measurable.comp hMap

theorem integrable_compressionError (μ : Measure Ω) (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (C : Ω → Matrix R n ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) :
    Integrable (fun ω => compressionError ν P (C ω)) μ := by
  have hE : Measurable (fun ω => compressionError ν P (C ω)) :=
    (measurable_compression_trace_error P C hC).stronglyMeasurable.integral_prod_right'.measurable
  apply (hMass.const_mul 2).mono' hE.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (compressionError_nonneg ν P (C ω))]
  exact compressionError_le_two_mass ν hn hd P hP _

theorem integrable_compression_trace_error_prod (μ : Measure Ω)
    (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (C : Ω → Matrix R n ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) :
    Integrable (fun p : Ω × Matrix.unitaryGroup n ℂ =>
      traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal (C p.1)) p.2)) (μ.prod ν) := by
  apply (integrable_prod_iff (measurable_compression_trace_error P C hC).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun ω => integrable_haar_compression_trace_error ν hd (C ω) P), ?_⟩
  simpa only [compressionError, Real.norm_of_nonneg (traceNorm_nonneg _)] using
    integrable_compressionError ν μ hn hd P hP C hC hMass

/-- The physical mean error of the auxiliary instrument conditional on its
parent trajectory. The density is the true branch mass divided by parent mass. -/
noncomputable def conditionalCompressionError (P : Matrix (Fin d) n ℂ) (C : Matrix R n ℂ) : ℝ :=
  ∫ U, (hsSq (Research.BornConservation.branch C (haarKraus P U)) / hsSq C) *
    traceNorm (normalizedPhysicalMarginal (Research.BornConservation.branch C (haarKraus P U)) -
      (d : ℝ)⁻¹ • (1 : Mat (Fin d))) ∂ν

omit [BorelSpace (Matrix.unitaryGroup n ℂ)] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem conditionalCompressionError_eq (P : Matrix (Fin d) n ℂ) (C : Matrix R n ℂ) :
    conditionalCompressionError ν P C = (hsSq C)⁻¹ * compressionError ν P C := by
  have heq (U : Matrix.unitaryGroup n ℂ) :
      (hsSq (Research.BornConservation.branch C (haarKraus P U)) / hsSq C) *
        traceNorm (normalizedPhysicalMarginal (Research.BornConservation.branch C (haarKraus P U)) -
          (d : ℝ)⁻¹ • (1 : Mat (Fin d))) = (hsSq C)⁻¹ *
        traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal C) U) := by
    rw [← centeredMarginal_haarKraus C P U, centeredMarginal_traceNorm_eq_born_error]
    simp only [Fintype.card_fin]
    ring
  simp_rw [conditionalCompressionError, heq]
  exact integral_const_mul _ _

omit [BorelSpace (Matrix.unitaryGroup n ℂ)] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem born_weight_conditionalCompressionError (P : Matrix (Fin d) n ℂ) (C : Matrix R n ℂ) :
    hsSq C * conditionalCompressionError ν P C = compressionError ν P C := by
  rw [conditionalCompressionError_eq]
  by_cases h : hsSq C = 0
  · have hC : C = 0 := (Research.BornConservation.bornWeight_eq_zero_iff C).mp h
    have he : compressionError ν P C = 0 := by
      rw [hC]
      simp [compressionError, physicalMarginal, Research.HaarCompression.haarCompression,
        Research.HaarCompression.compressed, Research.HaarCompression.conjugated,
        Research.QuantumHSCompression.tracelessPart]
    simp [h, he]
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

omit [BorelSpace (Matrix.unitaryGroup n ℂ)] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
theorem integral_conditionalCompressionError_born (μ : Measure Ω)
    (P : Matrix (Fin d) n ℂ) (C : Ω → Matrix R n ℂ) (hC : Measurable C) :
    (∫ ω, conditionalCompressionError ν P (C ω) ∂coefficientBornMeasure μ C) =
      ∫ ω, compressionError ν P (C ω) ∂μ := by
  have hD : Measurable (fun ω => ENNReal.ofReal (hsSq (C ω))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp hC).ennreal_ofReal
  have hfinite : ∀ᵐ ω ∂μ, ENNReal.ofReal (hsSq (C ω)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [coefficientBornMeasure,
    integral_withDensity_eq_integral_toReal_smul (μ := μ) hD hfinite
      (fun ω => conditionalCompressionError ν P (C ω))]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul, born_weight_conditionalCompressionError]

variable [DecidableEq R]

theorem haar_compression_transfer_homogeneous (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (C : Matrix R n ℂ) (r : ℕ) :
    schmidtMass C r ≤ (r : ℝ) / d * hsSq C + compressionError ν P C / 2 := by
  have h := instrument_spectral_transfer_homogeneous ν hd C (haarKraus P)
    (continuous_haarKraus P).measurable (integrable_haarKraus_gram ν P)
    (haarKraus_complete ν hn (by simpa using hd) P hP) (min r (Fintype.card n)) (min_le_right _ _)
  simp_rw [centeredMarginal_haarKraus] at h
  have hr : ((min r (Fintype.card n) : ℕ) : ℝ) / d ≤ (r : ℝ) / d :=
    div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left r (Fintype.card n))) (Nat.cast_nonneg _)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hr (hsSq_nonneg C)) _)

/-- The full outer Born average of module 07. All spectral and compression
integrability conditions are derived from the actual squared amplitudes.
The right side is a genuine joint product integral with the auxiliary Haar gate. -/
theorem born_averaged_spectral_transfer (μ : Measure Ω) [SFinite μ]
    (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (C : Ω → Matrix R n ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) (hmass : (∫ ω, hsSq (C ω) ∂μ) = 1) (r : ℕ) :
    (∫ ω, conditionalSchmidtMass (C ω) r ∂coefficientBornMeasure μ C) ≤
      (r : ℝ) / d + (∫ p : Ω × Matrix.unitaryGroup n ℂ,
        traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal (C p.1)) p.2)
          ∂μ.prod ν) / 2 := by
  have hE := integrable_compressionError ν μ hn hd P hP C hC hMass
  have hi := integral_mono (integrable_schmidtMass μ C hC hMass r)
    ((hMass.const_mul ((r : ℝ) / d)).add (hE.div_const 2))
    (fun ω => haar_compression_transfer_homogeneous ν hn hd P hP (C ω) r)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hMass.const_mul ((r : ℝ) / d)) (hE.div_const 2),
    integral_const_mul, integral_div, hmass, mul_one] at hi
  rw [integral_conditionalSchmidtMass_born μ C hC r,
    integral_prod _ (integrable_compression_trace_error_prod ν μ hn hd P hP C hC hMass)]
  exact hi

/-- The averaged inequality in the paper's own physical-error notation.
The conditional auxiliary outcome density and zero-parent convention are explicit. -/
theorem born_averaged_spectral_transfer_physical_error (μ : Measure Ω) [SFinite μ]
    (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (C : Ω → Matrix R n ℂ) (hC : Measurable C)
    (hMass : Integrable (fun ω => hsSq (C ω)) μ) (hmass : (∫ ω, hsSq (C ω) ∂μ) = 1) (r : ℕ) :
    (∫ ω, conditionalSchmidtMass (C ω) r ∂coefficientBornMeasure μ C) ≤
      (r : ℝ) / d +
        (∫ ω, conditionalCompressionError ν P (C ω) ∂coefficientBornMeasure μ C) / 2 := by
  rw [integral_conditionalCompressionError_born ν μ P C hC]
  have h := born_averaged_spectral_transfer ν μ hn hd P hP C hC hMass hmass r
  rw [integral_prod _ (integrable_compression_trace_error_prod ν μ hn hd P hP C hC hMass)] at h
  exact h

end AveragedCompression

section ActualCircuitLaw

open Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure

variable {q G : ℕ} {Q S R A B : Type*}
variable [Fintype Q] [Fintype S] [Fintype R] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq S] [DecidableEq A]
variable (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ) (cut : Q ≃ A × B)

noncomputable def cutTrajectoryCoefficient (p : GateArray q G × Record q η) : Matrix (R × B) A ℂ :=
  cutCoefficients cut (physicalAmplitude e (gateSequence p.1) (labelArray η p.2) ψ G)

omit [Fintype S] [DecidableEq Q] [DecidableEq A] in
theorem cutTrajectoryCoefficient_mass (p : GateArray q G × Record q η) :
    hsSq (cutTrajectoryCoefficient η e ψ cut p) = physicalWeight η e ψ p.1 p.2 := by
  rw [cutTrajectoryCoefficient, hsSq_cutCoefficients]
  rfl

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Record q η)] [MeasurableSingletonClass (Record q η)]

omit [Fintype S] [DecidableEq Q] [DecidableEq A] in
theorem measurable_cutTrajectoryCoefficient : Measurable (cutTrajectoryCoefficient η e ψ cut) := by
  have hm : Measurable (fun p : GateArray q G × Record q η =>
      physicalAmplitude e (gateSequence p.1) (labelArray η p.2) ψ G) := by
    apply measurable_pi_lambda
    intro r
    apply measurable_pi_lambda
    intro z
    exact measurable_from_prod_countable_left
      (fun b => measurable_physicalAmplitude e (labelArray η b) ψ G r z)
  exact (continuous_cutCoefficients cut).measurable.comp hm

omit [Fintype S] [DecidableEq Q] [DecidableEq A]
  [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] [MeasurableSingletonClass (Record q η)] in
theorem cutCoefficientBornMeasure_eq (μ : Measure (GateArray q G)) :
    coefficientBornMeasure (μ.prod Measure.count) (cutTrajectoryCoefficient η e ψ cut) =
      bornJoint η e ψ μ := by
  unfold coefficientBornMeasure bornJoint
  congr 1
  funext p
  rw [cutTrajectoryCoefficient_mass]

omit [DecidableEq A] in
theorem integrable_cutTrajectory_mass (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (hψ : amplitudeWeight ψ = 1) :
    Integrable (fun p => hsSq (cutTrajectoryCoefficient η e ψ cut p)) (μ.prod Measure.count) := by
  have hm : Measurable (fun p => hsSq (cutTrajectoryCoefficient η e ψ cut p)) :=
    Research.QuantumTensorization.measurable_hsSq.comp
      (measurable_cutTrajectoryCoefficient η e ψ cut)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with p
  rw [Real.norm_of_nonneg (hsSq_nonneg _), cutTrajectoryCoefficient_mass]
  calc
    _ ≤ ∑ r : Record q η, physicalWeight η e ψ p.1 r :=
      Finset.single_le_sum (fun r _ => physicalWeight_nonneg η e ψ p.1 r) (Finset.mem_univ _)
    _ = 1 := by rw [physicalWeight_sum, hψ]

omit [Fintype S] [DecidableEq Q] in
/-- The exact outer expectation in the original joint gate-and-record Born
law equals the baseline average of the actual homogeneous top-R mass. -/
theorem physical_cut_spectral_expectation (μ : Measure (GateArray q G)) (r : ℕ) :
    (∫ p, conditionalSchmidtMass (cutTrajectoryCoefficient η e ψ cut p) r ∂bornJoint η e ψ μ) =
      ∫ p, schmidtMass (cutTrajectoryCoefficient η e ψ cut p) r ∂μ.prod Measure.count := by
  rw [← cutCoefficientBornMeasure_eq η e ψ cut μ]
  exact integral_conditionalSchmidtMass_born _ _ (measurable_cutTrajectoryCoefficient η e ψ cut) r

/-- Integrability is proved for the actual finite circuit amplitudes and
physical law, not imposed as a hypothesis on the spectral observable. -/
theorem integrable_physical_cut_spectral_mass (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (hψ : amplitudeWeight ψ = 1) (r : ℕ) :
    Integrable (fun p => conditionalSchmidtMass (cutTrajectoryCoefficient η e ψ cut p) r)
      (bornJoint η e ψ μ) := by
  rw [← cutCoefficientBornMeasure_eq η e ψ cut μ]
  exact integrable_conditionalSchmidtMass_born _ _ (measurable_cutTrajectoryCoefficient η e ψ cut)
    (integrable_cutTrajectory_mass η e ψ cut μ hψ) r

omit [DecidableEq A] in
theorem integral_cutTrajectory_mass (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (hψ : amplitudeWeight ψ = 1) :
    (∫ p, hsSq (cutTrajectoryCoefficient η e ψ cut p) ∂μ.prod Measure.count) = 1 := by
  letI := bornJoint_isProbability η e ψ μ hψ
  have ht : (coefficientBornMeasure (μ.prod Measure.count)
      (cutTrajectoryCoefficient η e ψ cut)) Set.univ = 1 := by
    rw [cutCoefficientBornMeasure_eq]
    exact measure_univ
  rw [coefficientBornMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cutTrajectory_mass η e ψ cut μ hψ)
      (Filter.Eventually.of_forall (fun p => hsSq_nonneg _))] at ht
  have h := congrArg ENNReal.toReal ht
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun p => hsSq_nonneg _)),
    ENNReal.toReal_one] using h

variable {d : ℕ} [MeasurableSpace (Matrix.unitaryGroup A ℂ)] [BorelSpace (Matrix.unitaryGroup A ℂ)]

/-- Module 07's outer transfer step for the actual finite circuit, arbitrary
physical cut, original joint Born law, and independent auxiliary Haar compression.
No spectral measurability, trace-error integrability, mass-conservation, or
zero-branch premise is left for the caller to prove. -/
theorem physical_cut_born_averaged_spectral_transfer
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (ν : Measure (Matrix.unitaryGroup A ℂ)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hψ : amplitudeWeight ψ = 1) (hA : 0 < Fintype.card A) (hd : 0 < d)
    (P : Matrix (Fin d) A ℂ) (hP : P * P.conjTranspose = 1) (r : ℕ) :
    (∫ p, conditionalSchmidtMass (cutTrajectoryCoefficient η e ψ cut p) r ∂bornJoint η e ψ μ) ≤
      (r : ℝ) / d +
        (∫ z : (GateArray q G × Record q η) × Matrix.unitaryGroup A ℂ,
          traceNorm (Research.HaarCompression.haarCompression P
            (physicalMarginal (cutTrajectoryCoefficient η e ψ cut z.1)) z.2)
              ∂(μ.prod Measure.count).prod ν) / 2 := by
  classical
  rw [← cutCoefficientBornMeasure_eq η e ψ cut μ]
  exact born_averaged_spectral_transfer ν (μ.prod Measure.count) hA hd P hP
    (cutTrajectoryCoefficient η e ψ cut) (measurable_cutTrajectoryCoefficient η e ψ cut)
    (integrable_cutTrajectory_mass η e ψ cut μ hψ) (integral_cutTrajectory_mass η e ψ cut μ hψ) r

/-- The exact physical all-R transfer inequality after outer Born averaging. -/
theorem physical_cut_mean_error_transfer
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (ν : Measure (Matrix.unitaryGroup A ℂ)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hψ : amplitudeWeight ψ = 1) (hA : 0 < Fintype.card A) (hd : 0 < d)
    (P : Matrix (Fin d) A ℂ) (hP : P * P.conjTranspose = 1) (r : ℕ) :
    (∫ p, conditionalSchmidtMass (cutTrajectoryCoefficient η e ψ cut p) r ∂bornJoint η e ψ μ) ≤
      (r : ℝ) / d +
        (∫ p, conditionalCompressionError ν P (cutTrajectoryCoefficient η e ψ cut p)
          ∂bornJoint η e ψ μ) / 2 := by
  classical
  rw [← cutCoefficientBornMeasure_eq η e ψ cut μ]
  exact born_averaged_spectral_transfer_physical_error ν (μ.prod Measure.count) hA hd P hP
    (cutTrajectoryCoefficient η e ψ cut) (measurable_cutTrajectoryCoefficient η e ψ cut)
    (integrable_cutTrajectory_mass η e ψ cut μ hψ) (integral_cutTrajectory_mass η e ψ cut μ hψ) r

end ActualCircuitLaw

end Research.QuantumSpectralBorn
