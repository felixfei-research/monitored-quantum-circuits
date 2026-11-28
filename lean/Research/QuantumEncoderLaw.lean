import Research.QuantumInstrumentTransfer
import Research.HaarBornMeasure
import Research.EncodedInput

/-!
# The actual preselected encoder and its physical Born law

The same auxiliary Haar variable V defines E(V)=(PV)ᵀ. We compare the
amplitudes pointwise, so no change of Haar variables or additional law of
random isometries is needed.
-/

namespace Research.QuantumEncoderLaw

open scoped BigOperators Matrix ENNReal
open MeasureTheory
open Research.HaarChoiCore Research.HaarBornLaw Research.HaarBornMeasure
open Research.QuantumCutCore Research.QuantumInstrumentTransfer Research.EncodedInput
open Research.BornConservation

section BellEncoder

variable {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}

/-- The actual normalized Bell coefficient on any finite physical basis. -/
noncomputable def bellOn : Mat n :=
  (Real.sqrt (Fintype.card n : ℝ) : ℂ)⁻¹ • (1 : Mat n)

noncomputable def haarEncoder (P : Matrix (Fin d) n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    Matrix n (Fin d) ℂ := (P * V.val).transpose

theorem haarEncoder_isometry (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (V : Matrix.unitaryGroup n ℂ) : (haarEncoder P V).conjTranspose * haarEncoder P V = 1 := by
  have hv : V.val * V.val.conjTranspose = 1 := V.prop.2
  have hpv : (P * V.val) * (P * V.val).conjTranspose = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val V.val.conjTranspose, hv, Matrix.one_mul, hP]
  change (P * V.val).transpose.conjTranspose * (P * V.val).transpose = 1
  rw [Matrix.transpose_conjTranspose]
  have ht := congrArg Matrix.transpose hpv
  simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.conjTranspose_transpose] using ht

theorem haarEncoder_eq_conjugate_adjoint (P : Matrix (Fin d) n ℂ)
    (V : Matrix.unitaryGroup n ℂ) :
    haarEncoder P V = (V.val.conjTranspose * P.conjTranspose).map star := by
  ext i j
  simp only [haarEncoder, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, star_star]

theorem bellOn_reference : reference (bellOn (n := n)) =
    (1 / (Fintype.card n : ℂ)) • (1 : Mat n) := by
  have hs : (Real.sqrt (Fintype.card n : ℝ) : ℂ)⁻¹ *
      (Real.sqrt (Fintype.card n : ℝ) : ℂ)⁻¹ = (Fintype.card n : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, Research.QuantumChannel.sqrt_dimension_sq]
  simp [reference, bellOn, smul_smul, hs]

theorem bellOn_bornWeight (hn : 0 < Fintype.card n) : bornWeight (bellOn (n := n)) = 1 := by
  have hnC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply Complex.ofReal_injective
  rw [← trace_reference, bellOn_reference]
  simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hnC]

/-- Exact equation sc:encoder with both original square-root normalizations.
Left multiplication acts on the untouched Bell reference. -/
theorem compressedBell_eq_encodedInput (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    haarKraus P V * bellOn = encodedInput (haarEncoder P V) := by
  have hna : (0 : ℝ) < Fintype.card n := by exact_mod_cast hn
  have hda : (0 : ℝ) < d := by exact_mod_cast hd
  have hns : Real.sqrt (Fintype.card n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hna)
  have hds : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hda)
  have hs : Real.sqrt ((Fintype.card n : ℝ) / d) / Real.sqrt (Fintype.card n : ℝ) =
      (Real.sqrt (d : ℝ))⁻¹ := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp
  have hsC : (Real.sqrt ((Fintype.card n : ℝ) / d) : ℂ) *
      (Real.sqrt (Fintype.card n : ℝ) : ℂ)⁻¹ = (Real.sqrt (d : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast (show Real.sqrt ((Fintype.card n : ℝ) / d) *
      (Real.sqrt (Fintype.card n : ℝ))⁻¹ = (Real.sqrt (d : ℝ))⁻¹ by simpa only [div_eq_mul_inv] using hs)
  calc
    _ = ((Real.sqrt ((Fintype.card n : ℝ) / d) : ℂ) *
        (Real.sqrt (Fintype.card n : ℝ) : ℂ)⁻¹) • (P * V.val) := by
      ext i j
      simp only [haarKraus, bellOn, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Fintype.card_fin]
      ring
    _ = (Real.sqrt (d : ℝ) : ℂ)⁻¹ • (P * V.val) := by rw [hsC]
    _ = _ := by
      simp only [encodedInput, branch, bellCoefficient_eq_smul_one, haarEncoder,
        Matrix.transpose_transpose, Matrix.smul_mul, Matrix.one_mul]

/-- The auxiliary reference compression has density exactly one before
any circuit operation. -/
theorem compressedBell_bornWeight (hn : 0 < Fintype.card n) (hd : 0 < d)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1)
    (V : Matrix.unitaryGroup n ℂ) : bornWeight (haarKraus P V * bellOn) = 1 := by
  rw [compressedBell_eq_encodedInput hn hd]
  exact encodedInput_bornWeight hd _ (haarEncoder_isometry P hP V)

end BellEncoder

section ReferenceCommutation

variable {q : ℕ} {Q S R R' : Type*} [Fintype Q] [Fintype R] [DecidableEq S]

theorem physicalStep_left_mul (e : Q ≃ Pair q × S) (U : Gate q) (m : Labels q)
    (M : Matrix R' R ℂ) (ψ : Matrix R Q ℂ) :
    physicalStep e U m (M * ψ) = M * Matrix.of (physicalStep e U m ψ) := by
  ext r z
  simp only [physicalStep, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Untouched-reference compression commutes with every actual gate and
retained measurement projector, for each fixed full record. -/
theorem physicalAmplitude_left_mul (e : ℕ → Q ≃ Pair q × S)
    (U : ℕ → Gate q) (m : ℕ → Labels q) (M : Matrix R' R ℂ) (ψ : Matrix R Q ℂ) (t : ℕ) :
    physicalAmplitude e U m (M * ψ) t = M * Matrix.of (physicalAmplitude e U m ψ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [physicalAmplitude, ih, physicalStep_left_mul]
    rfl

end ReferenceCommutation

section ReferenceError

variable {Q n : Type*} [Fintype Q] [Fintype n]

theorem hsSq_transpose (C : Matrix n Q ℂ) : hsSq C.transpose = hsSq C := by
  unfold hsSq bornWeight
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

omit [Fintype n] in
theorem physicalMarginal_transpose (C : Matrix n Q ℂ) :
    physicalMarginal C.transpose = reference C := by
  ext i j
  simp [physicalMarginal, reference, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, mul_comm]

theorem normalizedPhysicalMarginal_transpose (C : Matrix n Q ℂ) :
    normalizedPhysicalMarginal C.transpose = normalizedReference C := by
  rw [normalizedPhysicalMarginal, physicalMarginal_transpose, hsSq_transpose, normalizedReference]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, hsSq]

variable {d : ℕ}

noncomputable def referenceError (C : Matrix (Fin d) Q ℂ) : ℝ :=
  traceNorm (normalizedReference C - (d : ℝ)⁻¹ • (1 : Mat (Fin d)))

theorem weighted_referenceError (C : Matrix (Fin d) Q ℂ) :
    hsSq C * referenceError C = traceNorm (centeredMarginal C.transpose) := by
  simpa only [hsSq_transpose, normalizedPhysicalMarginal_transpose, Fintype.card_fin,
    referenceError] using (centeredMarginal_traceNorm_eq_born_error C.transpose).symm

theorem weighted_referenceError_le_two_mass (hd : 0 < d) (C : Matrix (Fin d) Q ℂ) :
    hsSq C * referenceError C ≤ 2 * hsSq C := by
  rw [weighted_referenceError]
  simpa only [hsSq_transpose] using centeredMarginal_traceNorm_le (by simpa using hd) C.transpose

theorem measurable_weighted_referenceError :
    Measurable (fun C : Matrix (Fin d) Q ℂ => hsSq C * referenceError C) := by
  have hc : Continuous (fun C : Matrix (Fin d) Q ℂ => centeredMarginal C.transpose) := by
    unfold centeredMarginal physicalMarginal hsSq bornWeight
    fun_prop
  have hn := Research.QuantumTraceNorm.continuous_traceNorm_hermitian _ hc
    (fun C => centeredMarginal_isHermitian C.transpose)
  simpa only [← weighted_referenceError] using hn.measurable

variable [DecidableEq n]

/-- Exact temporal conversion from centered reference compression to the
true Born-weighted decoded experiment's reference error, including zero branches. -/
theorem haar_compressed_reference_error (C : Matrix n Q ℂ)
    (P : Matrix (Fin d) n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    traceNorm (Research.HaarCompression.haarCompression P (reference C) V) =
      hsSq (haarKraus P V * C) * referenceError (haarKraus P V * C) := by
  have hb : branch C.transpose (haarKraus P V) = (haarKraus P V * C).transpose := by
    simp only [branch, Matrix.transpose_mul]
  have hc := centeredMarginal_haarKraus C.transpose P V
  rw [hb, physicalMarginal_transpose] at hc
  rw [weighted_referenceError, hc]

end ReferenceError

section PhysicalLaw

variable {q G d : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]
variable [DecidableEq Q] [DecidableEq S]
variable (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (P : Matrix (Fin d) Q ℂ)

abbrev EncoderOutcome := (Matrix.unitaryGroup Q ℂ × GateArray q G) × Record q η

noncomputable def encodedAmplitude (p : EncoderOutcome (q := q) (Q := Q) η) : Matrix (Fin d) Q ℂ :=
  physicalAmplitude e (gateSequence p.1.2) (labelArray η p.2)
    (encodedInput (haarEncoder P p.1.1)) G

noncomputable def uncompressedBellAmplitude (p : EncoderOutcome (q := q) (Q := Q) η) : Mat Q :=
  Matrix.of (physicalAmplitude e (gateSequence p.1.2) (labelArray η p.2) (bellOn (n := Q)) G)

noncomputable def compressedBellAmplitude (p : EncoderOutcome (q := q) (Q := Q) η) : Matrix (Fin d) Q ℂ :=
  haarKraus P p.1.1 * uncompressedBellAmplitude η e p

omit [Fintype S] in
/-- Exact record-by-record equality after the complete actual monitored
circuit, with the same Haar variable, gates, and record. -/
theorem encodedAmplitude_eq_compressedBell (hQ : 0 < Fintype.card Q) (hd : 0 < d)
    (p : EncoderOutcome (q := q) (Q := Q) η) :
    encodedAmplitude η e P p = compressedBellAmplitude η e P p := by
  unfold encodedAmplitude compressedBellAmplitude uncompressedBellAmplitude
  rw [← compressedBell_eq_encodedInput hQ hd, physicalAmplitude_left_mul]

omit [Fintype S] in
theorem encodedAmplitude_weight (p : EncoderOutcome (q := q) (Q := Q) η) :
    hsSq (encodedAmplitude η e P p) =
      physicalWeight η e (encodedInput (haarEncoder P p.1.1)) p.1.2 p.2 := by
  rfl

theorem encodedAmplitude_record_sum (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (V : Matrix.unitaryGroup Q ℂ) (U : GateArray q G) :
    (∑ r : Record q η, hsSq (encodedAmplitude η e P ((V, U), r))) = 1 := by
  simp only [encodedAmplitude_weight]
  rw [physicalWeight_sum]
  exact encodedInput_bornWeight hd _ (haarEncoder_isometry P hP V)

variable [MeasurableSpace (Matrix.unitaryGroup Q ℂ)] [BorelSpace (Matrix.unitaryGroup Q ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)] [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Record q η)] [MeasurableSingletonClass (Record q η)]

omit [Fintype S] [MeasurableSpace (Record q η)] [MeasurableSingletonClass (Record q η)] in
theorem measurable_encodedAmplitude_entry (b : Record q η) (t : ℕ) (r : Fin d) (z : Q) :
    Measurable (fun p : Matrix.unitaryGroup Q ℂ × GateArray q G =>
      physicalAmplitude e (gateSequence p.2) (labelArray η b)
        (encodedInput (haarEncoder P p.1)) t r z) := by
  induction t generalizing z with
  | zero =>
    have hc : Continuous (fun V : Matrix.unitaryGroup Q ℂ => encodedInput (haarEncoder P V)) := by
      unfold encodedInput branch haarEncoder
      fun_prop
    exact ((continuous_apply_apply r z).comp' hc).measurable.comp' measurable_fst
  | succ t ih =>
    simp only [physicalAmplitude, physicalStep, Matrix.mulVec, dotProduct, embeddedGate]
    exact measurable_const.mul (Finset.measurable_sum _ (fun w _ =>
      (((measurable_gateSequence_entry t (e t z).1 (e t w).1).comp' measurable_snd).mul
        measurable_const).mul (ih w)))

omit [Fintype S] in
theorem measurable_encodedAmplitude : Measurable (encodedAmplitude η e P) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro z
  exact measurable_from_prod_countable_left
    (fun b => measurable_encodedAmplitude_entry η e P b G r z)

noncomputable def encoderBorn (ν : Measure (Matrix.unitaryGroup Q ℂ)) (μ : Measure (GateArray q G)) :
    Measure (EncoderOutcome (q := q) (Q := Q) η) :=
  ((ν.prod μ).prod Measure.count).withDensity
    (fun p => ENNReal.ofReal (hsSq (encodedAmplitude η e P p)))

noncomputable def compressedBellBorn (ν : Measure (Matrix.unitaryGroup Q ℂ))
    (μ : Measure (GateArray q G)) : Measure (EncoderOutcome (q := q) (Q := Q) η) :=
  ((ν.prod μ).prod Measure.count).withDensity
    (fun p => ENNReal.ofReal (hsSq (compressedBellAmplitude η e P p)))

omit [Fintype S] [BorelSpace (Matrix.unitaryGroup Q ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] [MeasurableSingletonClass (Record q η)] in
/-- Equality of the actual outcome measures. The independently sampled
encoder and the post-evolution reference compression have identical densities. -/
theorem encoderBorn_eq_compressedBellBorn (hQ : 0 < Fintype.card Q) (hd : 0 < d)
    (ν : Measure (Matrix.unitaryGroup Q ℂ)) (μ : Measure (GateArray q G)) :
    encoderBorn η e P ν μ = compressedBellBorn η e P ν μ := by
  unfold encoderBorn compressedBellBorn
  congr 1
  funext p
  rw [encodedAmplitude_eq_compressedBell η e P hQ hd]

theorem encoderBorn_isProbability (hd : 0 < d)
    (hP : P * P.conjTranspose = 1)
    (ν : Measure (Matrix.unitaryGroup Q ℂ)) [IsProbabilityMeasure ν]
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (encoderBorn η e P ν μ) := by
  have hD : Measurable (fun p => ENNReal.ofReal (hsSq (encodedAmplitude η e P p))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp'
      (measurable_encodedAmplitude η e P)).ennreal_ofReal
  constructor
  rw [encoderBorn, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ hD.aemeasurable]
  have hi (t : Matrix.unitaryGroup Q ℂ × GateArray q G) :
      (∫⁻ r : Record q η, ENNReal.ofReal (hsSq (encodedAmplitude η e P (t, r))) ∂Measure.count) = 1 := by
    rw [lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun r _ => hsSq_nonneg _),
      encodedAmplitude_record_sum η e P hd hP, ENNReal.ofReal_one]
  simp_rw [hi]
  simp

omit [Fintype S] [MeasurableSpace (Matrix.unitaryGroup Q ℂ)] [BorelSpace (Matrix.unitaryGroup Q ℂ)]
  [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)] [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
  [MeasurableSpace (Record q η)] [MeasurableSingletonClass (Record q η)] in
theorem encoded_referenceError_eq_compression (hQ : 0 < Fintype.card Q) (hd : 0 < d)
    (p : EncoderOutcome (q := q) (Q := Q) η) :
    hsSq (encodedAmplitude η e P p) * referenceError (encodedAmplitude η e P p) =
      traceNorm (Research.HaarCompression.haarCompression P
        (reference (uncompressedBellAmplitude η e p)) p.1.1) := by
  rw [encodedAmplitude_eq_compressedBell η e P hQ hd, compressedBellAmplitude]
  exact (haar_compressed_reference_error (uncompressedBellAmplitude η e p) P p.1.1).symm

theorem integrable_encoder_weighted_referenceError (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (ν : Measure (Matrix.unitaryGroup Q ℂ)) [IsProbabilityMeasure ν]
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ] :
    Integrable (fun p => hsSq (encodedAmplitude η e P p) * referenceError (encodedAmplitude η e P p))
      ((ν.prod μ).prod Measure.count) := by
  have hm : Measurable (fun p =>
      hsSq (encodedAmplitude η e P p) * referenceError (encodedAmplitude η e P p)) :=
    measurable_weighted_referenceError.comp' (measurable_encodedAmplitude η e P)
  apply (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [] with p
  have hδ : 0 ≤ referenceError (encodedAmplitude η e P p) := traceNorm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (hsSq_nonneg _) hδ)]
  have hp : hsSq (encodedAmplitude η e P p) ≤ 1 := by
    calc
      _ ≤ ∑ r : Record q η, hsSq (encodedAmplitude η e P (p.1, r)) :=
        Finset.single_le_sum (fun r _ => hsSq_nonneg _) (Finset.mem_univ p.2)
      _ = 1 := encodedAmplitude_record_sum η e P hd hP p.1.1 p.1.2
  exact (weighted_referenceError_le_two_mass hd _).trans (by linarith)

theorem integrable_encoder_referenceError (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (ν : Measure (Matrix.unitaryGroup Q ℂ)) [IsProbabilityMeasure ν]
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ] :
    Integrable (fun p => referenceError (encodedAmplitude η e P p)) (encoderBorn η e P ν μ) := by
  have hD : Measurable (fun p => ENNReal.ofReal (hsSq (encodedAmplitude η e P p))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp' (measurable_encodedAmplitude η e P)).ennreal_ofReal
  have hfinite : ∀ᵐ p ∂(ν.prod μ).prod Measure.count,
      ENNReal.ofReal (hsSq (encodedAmplitude η e P p)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  apply (integrable_withDensity_iff_integrable_smul' hD hfinite).mpr
  simpa only [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul] using
    integrable_encoder_weighted_referenceError η e P hd hP ν μ

omit [Fintype S] in
/-- The temporal compression integral is exactly the true mean reference
error of the preselected encoded-input experiment, with genuine Born weights. -/
theorem encoder_reference_error_integral (hQ : 0 < Fintype.card Q) (hd : 0 < d)
    (ν : Measure (Matrix.unitaryGroup Q ℂ)) (μ : Measure (GateArray q G)) :
    (∫ p, referenceError (encodedAmplitude η e P p) ∂encoderBorn η e P ν μ) =
      ∫ p, traceNorm (Research.HaarCompression.haarCompression P
        (reference (uncompressedBellAmplitude η e p)) p.1.1) ∂(ν.prod μ).prod Measure.count := by
  have hD : Measurable (fun p => ENNReal.ofReal (hsSq (encodedAmplitude η e P p))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp' (measurable_encodedAmplitude η e P)).ennreal_ofReal
  have hfinite : ∀ᵐ p ∂(ν.prod μ).prod Measure.count,
      ENNReal.ofReal (hsSq (encodedAmplitude η e P p)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [encoderBorn, integral_withDensity_eq_integral_toReal_smul hD hfinite
    (fun p => referenceError (encodedAmplitude η e P p))]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [ENNReal.toReal_ofReal (hsSq_nonneg _), smul_eq_mul,
    encoded_referenceError_eq_compression η e P hQ hd]

/-- Forgetting the physical measurement record leaves exactly the independent
encoder/gate product law. Thus compression induces no hidden reweighting of
preselected codes or circuit gates. -/
theorem encoderBorn_gate_marginal (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (ν : Measure (Matrix.unitaryGroup Q ℂ)) [IsProbabilityMeasure ν]
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ] :
    Measure.map Prod.fst (encoderBorn η e P ν μ) = ν.prod μ := by
  have hD : Measurable (fun p => ENNReal.ofReal (hsSq (encodedAmplitude η e P p))) :=
    (Research.QuantumTensorization.measurable_hsSq.comp' (measurable_encodedAmplitude η e P)).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply measurable_fst hs, encoderBorn,
    withDensity_apply _ (hs.preimage measurable_fst),
    ← lintegral_indicator (hs.preimage measurable_fst),
    lintegral_prod _ (hD.indicator (hs.preimage measurable_fst)).aemeasurable]
  have hi (t : Matrix.unitaryGroup Q ℂ × GateArray q G) :
      (∫⁻ r : Record q η, (Prod.fst ⁻¹' s).indicator
        (fun p => ENNReal.ofReal (hsSq (encodedAmplitude η e P p))) (t, r) ∂Measure.count) =
          s.indicator (fun _ => (1 : ℝ≥0∞)) t := by
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (show (t, _) ∈ Prod.fst ⁻¹' s from ht)]
      rw [lintegral_count, tsum_fintype,
        ← ENNReal.ofReal_sum_of_nonneg (fun r _ => hsSq_nonneg _),
        encodedAmplitude_record_sum η e P hd hP, ENNReal.ofReal_one]
    · simp [ht]
  simp_rw [hi]
  rw [lintegral_indicator hs]
  simp

end PhysicalLaw

end Research.QuantumEncoderLaw
