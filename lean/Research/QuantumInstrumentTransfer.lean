import Research.QuantumKyFanTransport
import Research.SpectralTransfer
import Research.HaarCompression

/-!
# Continuous instruments and deterministic spectral transfer

The instrument is represented by its actual rectangular Kraus matrix at each
outcome. Completeness is entrywise integration of K†K. The Haar coisometry
instance below derives that completeness from the proved first moment.
-/

namespace Research.QuantumInstrumentTransfer

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumRecoveryMatrix
open Research.QuantumKyFanTransport Research.SpectralKyFan Research.SpectralTransfer
open Research.QuantumPolarDecoder

section Marginals

variable {R n m : Type*} [Fintype R] [Fintype n] [Fintype m]

/-- The physical second marginal in the actual coefficient convention. -/
noncomputable def physicalMarginal (C : Matrix R n ℂ) : Mat n :=
  (C.conjTranspose * C).transpose

theorem physicalMarginal_posSemidef (C : Matrix R n ℂ) :
    (physicalMarginal C).PosSemidef :=
  (Matrix.posSemidef_conjTranspose_mul_self C).transpose

theorem physicalMarginal_trace (C : Matrix R n ℂ) :
    Matrix.trace (physicalMarginal C) = (hsSq C : ℂ) := by
  rw [physicalMarginal, Matrix.trace_transpose, Matrix.trace_mul_comm, trace_gram]

theorem physicalMarginal_realTrace (C : Matrix R n ℂ) :
    realTrace (physicalMarginal C) = hsSq C := by
  rw [realTrace, physicalMarginal_trace]
  rfl

omit [Fintype m] in
theorem physicalMarginal_branch (C : Matrix R n ℂ) (K : Matrix m n ℂ) :
    physicalMarginal (Research.BornConservation.branch C K) =
      K * physicalMarginal C * K.conjTranspose := by
  simp only [physicalMarginal, Research.BornConservation.branch,
    Matrix.conjTranspose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose, Matrix.mul_assoc]
  rfl

variable [DecidableEq n]

noncomputable def centeredMarginal (C : Matrix R n ℂ) : Mat n :=
  physicalMarginal C - (hsSq C / (Fintype.card n : ℝ)) • (1 : Mat n)

noncomputable def normalizedPhysicalMarginal (C : Matrix R n ℂ) : Mat n :=
  (hsSq C)⁻¹ • physicalMarginal C

theorem centeredMarginal_isHermitian (C : Matrix R n ℂ) :
    (centeredMarginal C).IsHermitian := by
  simp only [centeredMarginal, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    (physicalMarginal_posSemidef C).isHermitian.eq]

theorem centeredMarginal_eq_tracelessPart (C : Matrix R n ℂ) :
    centeredMarginal C = Research.QuantumHSCompression.tracelessPart (physicalMarginal C) := by
  ext i j
  simp only [centeredMarginal, Research.QuantumHSCompression.tracelessPart,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    physicalMarginal_trace, Complex.real_smul]
  by_cases h : i = j
  · simp only [if_pos h, mul_one]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  · simp [h]

omit [DecidableEq n] in
theorem hsSq_smul_normalizedPhysicalMarginal (C : Matrix R n ℂ) :
    hsSq C • normalizedPhysicalMarginal C = physicalMarginal C := by
  by_cases h : hsSq C = 0
  · have hC : C = 0 := (Research.BornConservation.bornWeight_eq_zero_iff C).mp h
    rw [h, zero_smul, hC]
    simp [physicalMarginal]
  · rw [normalizedPhysicalMarginal, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- The homogeneous trace error is exactly the Born-weighted normalized
error, including every zero-density branch. -/
theorem centeredMarginal_traceNorm_eq_born_error (C : Matrix R n ℂ) :
    traceNorm (centeredMarginal C) = hsSq C *
      traceNorm (normalizedPhysicalMarginal C -
        (Fintype.card n : ℝ)⁻¹ • (1 : Mat n)) := by
  have heq : centeredMarginal C = hsSq C •
      (normalizedPhysicalMarginal C - (Fintype.card n : ℝ)⁻¹ • (1 : Mat n)) := by
    rw [smul_sub, smul_smul, hsSq_smul_normalizedPhysicalMarginal,
      centeredMarginal, div_eq_mul_inv]
  rw [heq, traceNorm_real_smul, abs_of_nonneg (hsSq_nonneg C)]

theorem centeredMarginal_traceNorm_le (hn : 0 < Fintype.card n) (C : Matrix R n ℂ) :
    traceNorm (centeredMarginal C) ≤ 2 * hsSq C := by
  let T := physicalMarginal C
  let S : Mat n := (hsSq C / (Fintype.card n : ℝ)) • (1 : Mat n)
  have hT : T.PosSemidef := physicalMarginal_posSemidef C
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul
    (div_nonneg (hsSq_nonneg C) (Nat.cast_nonneg _))
  have hm : (T + S - centeredMarginal C).PosSemidef := by
    convert hS.add hS using 1
    dsimp only [centeredMarginal, T, S]
    abel
  have hp : (T + S + centeredMarginal C).PosSemidef := by
    convert hT.add hT using 1
    dsimp only [centeredMarginal, T, S]
    abel
  have hb := traceNorm_le_realTrace_of_envelope (centeredMarginal C) (T + S)
    (centeredMarginal_isHermitian C) hm hp
  have hn' : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have ht : realTrace (T + S) = 2 * hsSq C := by
    simp only [realTrace, Matrix.trace_add, Complex.add_re, T, S,
      physicalMarginal_trace, Complex.ofReal_re, Matrix.trace_smul,
      Matrix.trace_one, Complex.smul_re, Complex.natCast_re, smul_eq_mul]
    rw [div_mul_cancel₀ _ hn']
    ring
  exact hb.trans_eq ht

end Marginals

section EntryIntegrals

variable {Ω n m : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
variable (μ : Measure Ω)

omit [Fintype m] in
/-- Integration of an actual fixed rectangular sandwich. -/
theorem integrable_sandwich_entry (C : Matrix m n ℂ) (F : Ω → Mat n)
    (hF : ∀ i j, Integrable (fun ω => F ω i j) μ) (r s : m) :
    Integrable (fun ω => (C * F ω * C.conjTranspose) r s) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finset_sum _ (fun j _ =>
    (integrable_finset_sum _ (fun i _ => (hF i j).const_mul (C r i))).mul_const
      (C.conjTranspose j s))

omit [Fintype m] in
theorem integral_sandwich_entry (C : Matrix m n ℂ) (F : Ω → Mat n)
    (hF : ∀ i j, Integrable (fun ω => F ω i j) μ) (r s : m) :
    (∫ ω, (C * F ω * C.conjTranspose) r s ∂μ) =
      (C * Matrix.of (fun i j => ∫ ω, F ω i j ∂μ) * C.conjTranspose) r s := by
  simp only [Matrix.mul_apply]
  rw [integral_finset_sum _ (fun j _ =>
    (integrable_finset_sum _ (fun i _ => (hF i j).const_mul (C r i))).mul_const _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, integral_finset_sum _ (fun i _ => (hF i j).const_mul _)]
  simp only [integral_const_mul, Matrix.of_apply]

theorem integrable_realTrace (F : Ω → Mat n)
    (hF : ∀ i j, Integrable (fun ω => F ω i j) μ) :
    Integrable (fun ω => realTrace (F ω)) μ := by
  unfold realTrace Matrix.trace
  exact (integrable_finset_sum _ (fun i _ => hF i i)).re

theorem integral_realTrace (F : Ω → Mat n)
    (hF : ∀ i j, Integrable (fun ω => F ω i j) μ) :
    (∫ ω, realTrace (F ω) ∂μ) = realTrace (fun i j => ∫ ω, F ω i j ∂μ) := by
  unfold realTrace Matrix.trace
  simp only [Matrix.diag_apply]
  calc
    _ = (∫ ω, ∑ i, F ω i i ∂μ).re := by
      simpa only [RCLike.re_to_complex] using
        (_root_.integral_re (integrable_finset_sum Finset.univ (fun i _ => hF i i)))
    _ = _ := by rw [integral_finset_sum _ (fun i _ => hF i i)]

theorem integrable_realTrace_mul (P : Mat n) (F : Ω → Mat n)
    (hF : ∀ i j, Integrable (fun ω => F ω i j) μ) :
    Integrable (fun ω => realTrace (P * F ω)) μ := by
  apply integrable_realTrace μ _
  intro i j
  exact integrable_finset_sum _ (fun k _ => (hF k j).const_mul (P i k))

theorem integral_realTrace_mul (P : Mat n) (F : Ω → Mat n)
    (hF : ∀ i j, Integrable (fun ω => F ω i j) μ) :
    (∫ ω, realTrace (P * F ω) ∂μ) =
      realTrace (P * Matrix.of (fun i j => ∫ ω, F ω i j ∂μ)) := by
  have hPF : ∀ i j, Integrable (fun ω => (P * F ω) i j) μ := fun i j =>
    integrable_finset_sum Finset.univ (fun k _ => (hF k j).const_mul (P i k))
  rw [integral_realTrace μ (fun ω => P * F ω) hPF]
  congr 1
  ext i j
  change (∫ ω, ∑ k, P i k * F ω k j ∂μ) = ∑ k, P i k * ∫ ω, F ω k j ∂μ
  rw [integral_finset_sum _ (fun k _ => (hF k j).const_mul _)]
  simp only [integral_const_mul]

end EntryIntegrals

section ContinuousInstrument

variable {Ω R n m : Type*} [MeasurableSpace Ω]
variable [Fintype R] [Fintype n] [Fintype m] [DecidableEq n]
variable (μ : Measure Ω)

omit [Fintype R] [DecidableEq n] in
theorem integrable_reference_branch_entry (C : Matrix R n ℂ)
    (K : Ω → Matrix m n ℂ)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ)
    (r s : R) :
    Integrable (fun ω => Research.BornConservation.reference
      (Research.BornConservation.branch C (K ω)) r s) μ := by
  simp_rw [Research.BornConservation.reference_branch]
  exact integrable_sandwich_entry μ C
    (fun ω => ((K ω).conjTranspose * K ω).transpose) (fun i j => hK j i) r s

omit [Fintype R] in
theorem integral_reference_branch_entry (C : Matrix R n ℂ)
    (K : Ω → Matrix m n ℂ)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ)
    (hcomplete : ∀ i j, (∫ ω, ((K ω).conjTranspose * K ω) i j ∂μ) = (1 : Mat n) i j)
    (r s : R) :
    (∫ ω, Research.BornConservation.reference
      (Research.BornConservation.branch C (K ω)) r s ∂μ) =
      Research.BornConservation.reference C r s := by
  simp_rw [Research.BornConservation.reference_branch]
  rw [integral_sandwich_entry μ C
    (fun ω => ((K ω).conjTranspose * K ω).transpose) (fun i j => hK j i)]
  have heq : Matrix.of (fun i j => ∫ ω, ((K ω).conjTranspose * K ω).transpose i j ∂μ) = (1 : Mat n) := by
    ext i j
    change (∫ ω, ((K ω).conjTranspose * K ω) j i ∂μ) = (1 : Mat n) i j
    rw [hcomplete]
    simp only [Matrix.one_apply, eq_comm]
  rw [heq, Matrix.mul_one]
  rfl

omit [DecidableEq n] in
theorem integrable_branch_mass (C : Matrix R n ℂ)
    (K : Ω → Matrix m n ℂ)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ) :
    Integrable (fun ω => hsSq (Research.BornConservation.branch C (K ω))) μ := by
  have h := integrable_realTrace μ
    (fun ω => Research.BornConservation.reference (Research.BornConservation.branch C (K ω)))
    (integrable_reference_branch_entry μ C K hK)
  simpa only [Research.BornConservation.reference, realTrace_gram] using h

theorem integral_branch_mass (C : Matrix R n ℂ)
    (K : Ω → Matrix m n ℂ)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ)
    (hcomplete : ∀ i j, (∫ ω, ((K ω).conjTranspose * K ω) i j ∂μ) = (1 : Mat n) i j) :
    (∫ ω, hsSq (Research.BornConservation.branch C (K ω)) ∂μ) = hsSq C := by
  have h := integral_realTrace μ
    (fun ω => Research.BornConservation.reference (Research.BornConservation.branch C (K ω)))
    (integrable_reference_branch_entry μ C K hK)
  simp_rw [integral_reference_branch_entry μ C K hK hcomplete] at h
  simpa only [Research.BornConservation.reference, realTrace_gram] using h

variable [DecidableEq m]

omit [DecidableEq n] in
theorem integrable_branch_trace_error (hm : 0 < Fintype.card m)
    (C : Matrix R n ℂ) (K : Ω → Matrix m n ℂ) (hKm : Measurable K)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ) :
    Integrable (fun ω => traceNorm (centeredMarginal
      (Research.BornConservation.branch C (K ω)))) μ := by
  have hZ : Measurable (fun ω => Research.BornConservation.branch C (K ω)) := by
    exact (continuous_const.matrix_mul continuous_id.matrix_transpose).measurable.comp hKm
  have hG : Continuous (fun Z : Matrix R m ℂ => physicalMarginal Z) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).matrix_transpose
  have hM : Measurable (fun ω => centeredMarginal
      (Research.BornConservation.branch C (K ω))) := by
    exact (hG.measurable.comp hZ).sub
      (((Research.QuantumTensorization.measurable_hsSq.comp hZ).div_const _).smul measurable_const)
  apply ((integrable_branch_mass μ C K hK).const_mul 2).mono'
    (Research.QuantumTensorization.measurable_traceNorm_hermitian _ hM
      (fun ω => centeredMarginal_isHermitian _)).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  exact centeredMarginal_traceNorm_le hm _

end ContinuousInstrument

section FixedEffectTransfer

variable {R : Type*} [Fintype R] [DecidableEq R] {d : ℕ}

omit [DecidableEq R] in
theorem centeredMarginal_traceNorm_eq_gram (C : Matrix R (Fin d) ℂ) :
    traceNorm (centeredMarginal C) =
      traceNorm (C.conjTranspose * C - (hsSq C / (d : ℝ)) • (1 : Mat (Fin d))) := by
  have hh : (C.conjTranspose * C - (hsSq C / (d : ℝ)) • (1 : Mat (Fin d))).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      star_trivial, Matrix.conjTranspose_one,
      (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian.eq]
  have heq : centeredMarginal C =
      (C.conjTranspose * C - (hsSq C / (d : ℝ)) • (1 : Mat (Fin d))).transpose := by
    simp only [centeredMarginal, physicalMarginal, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Fintype.card_fin]
  rw [heq, traceNorm_transpose_hermitian _ hh]

/-- A fixed reference effect is bounded after every actual pure branch.
There is no reference-space rank restriction and no random spectral function
in this pointwise statement. -/
theorem reference_effect_branch_bound (hd : 0 < d) (C : Matrix R (Fin d) ℂ)
    (P : Mat R) (hP : P.PosSemidef) (hP1 : ((1 : Mat R) - P).PosSemidef)
    (r : ℕ) (hr : r ≤ d) (htr : realTrace P ≤ r) :
    realTrace (P * (C * C.conjTranspose)) ≤
      (r : ℝ) / d * hsSq C + traceNorm (centeredMarginal C) / 2 := by
  have hr' : r ≤ Fintype.card (Fin d) := by simpa using hr
  have h := effect_le_kyFan (C.conjTranspose * C)
    (Matrix.posSemidef_conjTranspose_mul_self C) r hr' (toLogicalEffect C P)
    (toLogicalEffect_posSemidef C P hP) (toLogicalEffect_le_one C P hP1)
    ((toLogicalEffect_trace_le C P hP).trans htr)
  rw [toLogicalEffect_energy] at h
  have hu := kyFan_uniform_bound (by simpa using hd)
    (C.conjTranspose * C) (Matrix.posSemidef_conjTranspose_mul_self C) r hr'
  have ht : realTrace (C.conjTranspose * C) = hsSq C := by
    unfold realTrace
    rw [Matrix.trace_mul_comm, trace_gram]
    rfl
  rw [ht, Fintype.card_fin, ← centeredMarginal_traceNorm_eq_gram] at hu
  exact h.trans hu

end FixedEffectTransfer


section ReferenceEffect

variable {R n : Type*} [Fintype R] [Fintype n] [DecidableEq R] [DecidableEq n]

/-- A fixed attaining effect on the reference, for an arbitrary finite input
basis. The effect is explicitly transported through the proven polar factor. -/
theorem exists_reference_attaining_effect (C : Matrix R n ℂ) (r : ℕ)
    (hr : r ≤ Fintype.card n) :
    ∃ Q : Mat R, Q.PosSemidef ∧ ((1 : Mat R) - Q).PosSemidef ∧
      realTrace Q ≤ r ∧ realTrace (Q * (C * C.conjTranspose)) =
        kyFan (physicalMarginal C) (physicalMarginal_posSemidef C) r hr := by
  let e := (Fintype.equivFin n).symm
  let C' : Matrix R (Fin (Fintype.card n)) ℂ := C.submatrix id e
  have hleft : C' * C'.conjTranspose = C * C.conjTranspose := by
    simp only [C', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  have hright : C'.conjTranspose * C' = (C.conjTranspose * C).submatrix e e := by
    simp only [C', Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv C.conjTranspose C e (Equiv.refl R) e
  obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect (C'.conjTranspose * C')
    (Matrix.posSemidef_conjTranspose_mul_self C') r (by simpa using hr)
  let Q := toPhysicalEffect C' P
  refine ⟨Q, toPhysicalEffect_posSemidef C' P hP, toPhysicalEffect_le_one C' P hP1,
    (toPhysicalEffect_trace_le C' P hP).trans htr.le, ?_⟩
  have hg : kyFan (C'.conjTranspose * C') (Matrix.posSemidef_conjTranspose_mul_self C') r
      (by simpa using hr) =
      kyFan (C.conjTranspose * C) (Matrix.posSemidef_conjTranspose_mul_self C) r hr := by
    have h := kyFan_submatrix_equiv (C.conjTranspose * C)
      (Matrix.posSemidef_conjTranspose_mul_self C) e r hr
    simpa only [← hright] using h
  calc
    _ = realTrace (Q * (C' * C'.conjTranspose)) := by rw [hleft]
    _ = realTrace (P * (C'.conjTranspose * C')) := toPhysicalEffect_energy C' P
    _ = _ := hvalue.trans (hg.trans (kyFan_transpose _
      (Matrix.posSemidef_conjTranspose_mul_self C) r hr).symm)

end ReferenceEffect

section SpectralInstrument

variable {Ω R n : Type*} [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
variable [Fintype n] [DecidableEq n] {d : ℕ} (μ : Measure Ω)

/-- Deterministic transfer for a genuine continuous one-Kraus instrument.
The only instrument hypotheses are measurability, integrable K†K entries,
and its actual integral completeness. The error's integrability is derived.
The proof integrates one fixed attaining effect, not a random Ky Fan value. -/
theorem instrument_spectral_transfer_homogeneous (hd : 0 < d)
    (C : Matrix R n ℂ) (K : Ω → Matrix (Fin d) n ℂ)
    (hKm : Measurable K)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ)
    (hcomplete : ∀ i j, (∫ ω, ((K ω).conjTranspose * K ω) i j ∂μ) =
      (1 : Mat n) i j) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan (physicalMarginal C) (physicalMarginal_posSemidef C) r hr ≤
      (r : ℝ) / d * hsSq C +
        (∫ ω, traceNorm (centeredMarginal (Research.BornConservation.branch C (K ω))) ∂μ) / 2 := by
  have hmass := integrable_branch_mass μ C K hK
  have herr := integrable_branch_trace_error μ (by simpa using hd) C K hKm hK
  have herr0 : 0 ≤ ∫ ω,
      traceNorm (centeredMarginal (Research.BornConservation.branch C (K ω))) ∂μ :=
    integral_nonneg (fun _ => traceNorm_nonneg _)
  by_cases hrd : r ≤ d
  · obtain ⟨Q, hQ, hQ1, hQtr, hvalue⟩ := exists_reference_attaining_effect C r hr
    have hRef := integrable_reference_branch_entry μ C K hK
    have hleft := integrable_realTrace_mul μ Q
      (fun ω => Research.BornConservation.reference (Research.BornConservation.branch C (K ω))) hRef
    have hi := integral_mono hleft ((hmass.const_mul ((r : ℝ) / d)).add (herr.div_const 2))
      (fun ω => reference_effect_branch_bound hd (Research.BornConservation.branch C (K ω))
        Q hQ hQ1 r hrd hQtr)
    simp only [Pi.add_apply] at hi
    rw [integral_add (hmass.const_mul ((r : ℝ) / d)) (herr.div_const 2), integral_const_mul,
      integral_div, integral_branch_mass μ C K hK hcomplete] at hi
    have havg : (∫ ω, realTrace (Q * Research.BornConservation.reference
        (Research.BornConservation.branch C (K ω))) ∂μ) =
        realTrace (Q * (C * C.conjTranspose)) := by
      rw [integral_realTrace_mul μ Q _ hRef]
      congr 1
      congr 1
      ext i j
      exact integral_reference_branch_entry μ C K hK hcomplete i j
    rw [havg] at hi
    rw [hvalue] at hi
    exact hi
  · have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hrdR : (d : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hrd))
    have hratio : 1 ≤ (r : ℝ) / d := (le_div_iff₀ hdR).mpr (by simpa using hrdR)
    have hp := mul_le_mul_of_nonneg_right hratio (hsSq_nonneg C)
    have ht := kyFan_le_trace (physicalMarginal C) (physicalMarginal_posSemidef C) r
      hr
    rw [physicalMarginal_realTrace] at ht
    nlinarith

/-- The exact normalized statement of module 07. The integral contains
physical Born densities and the actual normalized output marginal. -/
theorem instrument_spectral_transfer (hd : 0 < d)
    (C : Matrix R n ℂ) (hC : hsSq C = 1)
    (K : Ω → Matrix (Fin d) n ℂ) (hKm : Measurable K)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ)
    (hcomplete : ∀ i j, (∫ ω, ((K ω).conjTranspose * K ω) i j ∂μ) =
      (1 : Mat n) i j) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan (physicalMarginal C) (physicalMarginal_posSemidef C) r hr ≤
      (r : ℝ) / d + (∫ ω,
        hsSq (Research.BornConservation.branch C (K ω)) *
          traceNorm (normalizedPhysicalMarginal (Research.BornConservation.branch C (K ω)) -
            (d : ℝ)⁻¹ • (1 : Mat (Fin d))) ∂μ) / 2 := by
  have h := instrument_spectral_transfer_homogeneous μ hd C K hKm hK hcomplete r hr
  simpa only [hC, mul_one, centeredMarginal_traceNorm_eq_born_error, Fintype.card_fin] using h

end SpectralInstrument

section HaarInstrument

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The original normalized coisometry instrument's actual single Kraus
operator, with its square-root amplitude normalization. -/
noncomputable def haarKraus (P : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) : Matrix m n ℂ :=
  Real.sqrt ((Fintype.card n : ℝ) / Fintype.card m) • (P * U.val)

theorem continuous_haarKraus (P : Matrix m n ℂ) : Continuous (haarKraus P) := by
  exact (continuous_const.matrix_mul continuous_subtype_val).const_smul _

theorem haarKraus_gram (P : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    (haarKraus P U).conjTranspose * haarKraus P U =
      ((Fintype.card n : ℝ) / Fintype.card m) •
        (U.val.conjTranspose * (P.conjTranspose * P) * U.val) := by
  have hs : Real.sqrt ((Fintype.card n : ℝ) / Fintype.card m) *
      Real.sqrt ((Fintype.card n : ℝ) / Fintype.card m) =
        (Fintype.card n : ℝ) / Fintype.card m :=
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simp only [haarKraus, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype m] in
theorem adjoint_conjugation_entry (Y : Mat n) (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    (U.val.conjTranspose * Y * U.val) i j =
      ∑ b, ∑ a, Y a b * (U b j * star (U a i)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]

omit [Fintype m] in
theorem integrable_adjoint_conjugation_entry (Y : Mat n) (i j : n) :
    Integrable (fun U : Matrix.unitaryGroup n ℂ =>
      (U.val.conjTranspose * Y * U.val) i j) μ := by
  simp_rw [adjoint_conjugation_entry]
  exact integrable_finset_sum _ (fun b _ => integrable_finset_sum _ (fun a _ =>
    (Research.HaarChoiCore.integrable_unitary_entry_product μ b j a i).const_mul (Y a b)))

theorem integrable_haarKraus_gram (P : Matrix m n ℂ) (i j : n) :
    Integrable (fun U => ((haarKraus P U).conjTranspose * haarKraus P U) i j) μ := by
  simp only [haarKraus_gram, Matrix.smul_apply, Complex.real_smul]
  exact (integrable_adjoint_conjugation_entry μ (P.conjTranspose * P) i j).const_mul _

variable [μ.IsMulLeftInvariant]

omit [Fintype m] in
theorem integral_adjoint_conjugation_entry (Y : Mat n) (i j : n) :
    (∫ U : Matrix.unitaryGroup n ℂ, (U.val.conjTranspose * Y * U.val) i j ∂μ) =
      if i = j then (Fintype.card n : ℂ)⁻¹ * Matrix.trace Y else 0 := by
  simp_rw [adjoint_conjugation_entry]
  rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ (fun a _ =>
    (Research.HaarChoiCore.integrable_unitary_entry_product μ b j a i).const_mul (Y a b)))]
  simp_rw [integral_finset_sum _ (fun a _ =>
    (Research.HaarChoiCore.integrable_unitary_entry_product μ _ j a i).const_mul (Y a _)),
    integral_const_mul, Research.HaarChoiCore.haar_entry_product]
  by_cases hij : i = j
  · subst j
    simp [Matrix.trace, Finset.mul_sum, mul_comm]
  · simp [hij, Ne.symm hij]

/-- Actual Haar coisometry completeness, derived from the normalized left
Haar first moment. No covariance or trace-preservation premise is supplied. -/
theorem haarKraus_complete (hn : 0 < Fintype.card n) (hm : 0 < Fintype.card m)
    [DecidableEq m] (P : Matrix m n ℂ) (hP : P * P.conjTranspose = 1) (i j : n) :
    (∫ U, ((haarKraus P U).conjTranspose * haarKraus P U) i j ∂μ) = (1 : Mat n) i j := by
  simp only [haarKraus_gram, Matrix.smul_apply, Complex.real_smul]
  rw [integral_const_mul, integral_adjoint_conjugation_entry]
  have htrace : Matrix.trace (P.conjTranspose * P) = Fintype.card m := by
    rw [Matrix.trace_mul_comm, hP, Matrix.trace_one]
  rw [htrace]
  have hnC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hmC : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  by_cases hij : i = j
  · simp only [Matrix.one_apply, hij, if_true]
    push_cast
    field_simp
  · simp [hij]

variable [DecidableEq m]

omit [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
  [DecidableEq m] in
theorem haarKraus_physicalMarginal {R : Type*} [Fintype R]
    (C : Matrix R n ℂ) (P : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    physicalMarginal (Research.BornConservation.branch C (haarKraus P U)) =
      ((Fintype.card n : ℂ) / Fintype.card m) •
        Research.HaarCompression.compressed P (physicalMarginal C) U := by
  rw [physicalMarginal_branch]
  have hs : Real.sqrt ((Fintype.card n : ℝ) / Fintype.card m) *
      Real.sqrt ((Fintype.card n : ℝ) / Fintype.card m) =
        (Fintype.card n : ℝ) / Fintype.card m :=
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simp only [haarKraus, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Matrix.conjTranspose_mul,
    Research.HaarCompression.compressed, Research.HaarCompression.conjugated,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  rfl

omit [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)] in
/-- Exact bridge between the physical Born output and the local compression
map whose sharp covariance and complete Hilbert--Schmidt bound were proved. -/
theorem centeredMarginal_haarKraus {R : Type*} [Fintype R]
    (C : Matrix R n ℂ) (P : Matrix m n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    centeredMarginal (Research.BornConservation.branch C (haarKraus P U)) =
      Research.HaarCompression.haarCompression P (physicalMarginal C) U := by
  rw [centeredMarginal_eq_tracelessPart, haarKraus_physicalMarginal,
    Research.HaarCompression.haarCompression_eq_traceless_normalized]

end HaarInstrument

section AllRanks

variable {R n : Type*} [Fintype R] [Fintype n] [DecidableEq n]

/-- The actual top-R eigenvalue mass, with the usual zero padding when R
exceeds the physical dimension. -/
noncomputable def schmidtMass (C : Matrix R n ℂ) (r : ℕ) : ℝ :=
  kyFan (physicalMarginal C) (physicalMarginal_posSemidef C) (min r (Fintype.card n))
    (min_le_right r (Fintype.card n))

theorem schmidtMass_of_le (C : Matrix R n ℂ) (r : ℕ) (hr : r ≤ Fintype.card n) :
    schmidtMass C r =
      kyFan (physicalMarginal C) (physicalMarginal_posSemidef C) r hr := by
  simp only [schmidtMass, min_eq_left hr]

theorem schmidtMass_eq_trace_of_ge (C : Matrix R n ℂ) (r : ℕ) (hr : Fintype.card n ≤ r) :
    schmidtMass C r = hsSq C := by
  have hupper := kyFan_le_trace (physicalMarginal C) (physicalMarginal_posSemidef C) (Fintype.card n)
    (by simp)
  have hlower := effect_le_kyFan (physicalMarginal C) (physicalMarginal_posSemidef C) (Fintype.card n)
    (by simp) (1 : Mat n) Matrix.PosSemidef.one
    (by simpa using (Matrix.PosSemidef.zero : (0 : Mat n).PosSemidef))
    (by simp [realTrace])
  simp only [Matrix.one_mul, physicalMarginal_realTrace] at hlower hupper
  simpa only [schmidtMass, min_eq_right hr] using le_antisymm hupper hlower

variable [DecidableEq R] {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
variable (μ : Measure Ω)

/-- The source transfer statement for every natural R, including R>d and
R beyond the input dimension. -/
theorem instrument_spectral_transfer_all_ranks (hd : 0 < d)
    (C : Matrix R n ℂ) (hC : hsSq C = 1)
    (K : Ω → Matrix (Fin d) n ℂ) (hKm : Measurable K)
    (hK : ∀ i j, Integrable (fun ω => ((K ω).conjTranspose * K ω) i j) μ)
    (hcomplete : ∀ i j, (∫ ω, ((K ω).conjTranspose * K ω) i j ∂μ) =
      (1 : Mat n) i j) (r : ℕ) :
    schmidtMass C r ≤ (r : ℝ) / d + (∫ ω,
      hsSq (Research.BornConservation.branch C (K ω)) *
        traceNorm (normalizedPhysicalMarginal (Research.BornConservation.branch C (K ω)) -
          (d : ℝ)⁻¹ • (1 : Mat (Fin d))) ∂μ) / 2 := by
  have h := instrument_spectral_transfer μ hd C hC K hKm hK hcomplete (min r (Fintype.card n))
    (min_le_right _ _)
  have hr : ((min r (Fintype.card n) : ℕ) : ℝ) / d ≤ (r : ℝ) / d :=
    div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left r (Fintype.card n))) (Nat.cast_nonneg _)
  exact h.trans (add_le_add_right hr _)

end AllRanks

section ActualHaarTransfer

variable {R n : Type*} [Fintype R] [DecidableEq R] [Fintype n] [DecidableEq n] {d : ℕ}
variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)]
  [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

/-- Full deterministic spectral transfer for the original Haar coisometry
compression, expressed in its physical Born-weighted normalized outputs.
All regularity and integral completeness premises are discharged here. -/
theorem haar_instrument_spectral_transfer (hn : 0 < Fintype.card n) (hd : 0 < d)
    (C : Matrix R n ℂ) (hC : hsSq C = 1)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1) (r : ℕ) :
    schmidtMass C r ≤ (r : ℝ) / d + (∫ U,
      hsSq (Research.BornConservation.branch C (haarKraus P U)) *
        traceNorm (normalizedPhysicalMarginal (Research.BornConservation.branch C (haarKraus P U)) -
          (d : ℝ)⁻¹ • (1 : Mat (Fin d))) ∂μ) / 2 := by
  exact instrument_spectral_transfer_all_ranks μ hd C hC (haarKraus P)
    (continuous_haarKraus P).measurable (integrable_haarKraus_gram μ P)
    (haarKraus_complete μ hn (by simpa using hd) P hP) r

/-- The same theorem directly consumes the centered compression map used
by the proved global interface estimate, with its exact physical normalization. -/
theorem haar_compression_spectral_transfer (hn : 0 < Fintype.card n) (hd : 0 < d)
    (C : Matrix R n ℂ) (hC : hsSq C = 1)
    (P : Matrix (Fin d) n ℂ) (hP : P * P.conjTranspose = 1) (r : ℕ) :
    schmidtMass C r ≤ (r : ℝ) / d +
      (∫ U, traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal C) U) ∂μ) / 2 := by
  have h := haar_instrument_spectral_transfer μ hn hd C hC P hP r
  have heq (U : Matrix.unitaryGroup n ℂ) :
      hsSq (Research.BornConservation.branch C (haarKraus P U)) *
        traceNorm (normalizedPhysicalMarginal (Research.BornConservation.branch C (haarKraus P U)) -
          (d : ℝ)⁻¹ • (1 : Mat (Fin d))) =
      traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal C) U) := by
    simpa only [Fintype.card_fin, centeredMarginal_haarKraus] using
      (centeredMarginal_traceNorm_eq_born_error
        (Research.BornConservation.branch C (haarKraus P U))).symm
  simp_rw [heq] at h
  exact h

omit [DecidableEq R] [μ.IsMulLeftInvariant] in
theorem integrable_haar_compression_trace_error (hd : 0 < d)
    (C : Matrix R n ℂ) (P : Matrix (Fin d) n ℂ) :
    Integrable (fun U =>
      traceNorm (Research.HaarCompression.haarCompression P (physicalMarginal C) U)) μ := by
  have h := integrable_branch_trace_error μ (by simpa using hd) C (haarKraus P)
    (continuous_haarKraus P).measurable (integrable_haarKraus_gram μ P)
  simpa only [centeredMarginal_haarKraus] using h

end ActualHaarTransfer

end Research.QuantumInstrumentTransfer
