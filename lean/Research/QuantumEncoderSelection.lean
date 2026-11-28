import Research.QuantumRecordHistory
import Research.QuantumEncoderLaw
import Research.QuantumRecoveryTree
import Research.QuantumDiamondObservable
import Research.QuantumRawInstrument

/-!
# One preselected encoder for the literal raw circuit and all physical prefixes

All observables use the original complete after-layer instrument and its
actual record-dependent polar decoder. Their measurability and finite
integrability are derived before applying the first-moment code selection.
-/

namespace Research.QuantumEncoderSelection

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory
open Research.HaarChoiCore Research.BornConservation Research.InstrumentTree
open Research.EncodedInput Research.QuantumCutCore Research.QuantumTraceNorm
open Research.QuantumTracePrefix Research.QuantumRecoveryMatrix Research.QuantumRecoveryTree
open Research.QuantumEncoderLaw Research.QuantumPolarDecoder Research.QuantumDiamond
open Research.QuantumDiamondObservable Research.QuantumPositiveRootRegularity

section RecoveryRegularity

variable {A : ℕ → Type*} {Q Ω : Type*} {d : ℕ}
variable [∀ t, Fintype (A t)] [Fintype Q] [DecidableEq Q] [MeasurableSpace Ω]
variable (E : Ω → Matrix Q (Fin d) ℂ) (K : Ω → Instrument A (fun _ => Q))

omit [∀ t, Fintype (A t)] [DecidableEq Q] in
theorem measurable_historyKraus (hE : Measurable E)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a)) (t : ℕ) (h : History A t) :
    Measurable (fun ω => historyKraus (E ω) (K ω) t h) := by
  induction t with
  | zero => exact hE
  | succ t ih =>
    rcases h with ⟨h, a⟩
    have hm : Measurable (fun p : Mat Q × Matrix Q (Fin d) ℂ => p.1 * p.2) :=
      (show Continuous (fun p : Mat Q × Matrix Q (Fin d) ℂ => p.1 * p.2) by fun_prop).measurable
    exact hm.comp' ((hK t h a).prodMk (ih h))

theorem sum_hsSq_historyKraus (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (hE : E.conjTranspose * E = 1) (t : ℕ)
    (hc : ∀ k, k < t → CompleteAt K k) :
    (∑ h : History A t, hsSq (historyKraus E K t h)) = (d : ℝ) := by
  have h := congrArg (fun X : Mat (Fin d) => (Matrix.trace X).re)
    (historyKraus_complete (A := A) (Q := fun _ => Q) E K hE t hc)
  have he (h : History A t) :
      realTrace ((historyKraus E K t h).conjTranspose * historyKraus E K t h) =
        hsSq (historyKraus E K t h) := by
    unfold realTrace
    rw [Matrix.trace_mul_comm, trace_gram]
    rfl
  simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_one,
    Fintype.card_fin, Complex.natCast_re] at h
  change (∑ h : History A t, realTrace ((historyKraus E K t h).conjTranspose *
    historyKraus E K t h)) = (d : ℝ) at h
  simpa only [he] using h

theorem historyKraus_hsSq_le (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (hE : E.conjTranspose * E = 1) (t : ℕ)
    (hc : ∀ k, k < t → CompleteAt K k) (h : History A t) :
    hsSq (historyKraus E K t h) ≤ (d : ℝ) := by
  rw [← sum_hsSq_historyKraus E K hE t hc]
  exact Finset.single_le_sum (fun h _ => hsSq_nonneg _) (Finset.mem_univ h)

theorem measurable_positiveHistory (hE : Measurable E)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a))
    (hiso : ∀ ω, (E ω).conjTranspose * E ω = 1)
    (hc : ∀ ω t, CompleteAt (K ω) t) (t : ℕ) :
    Measurable (fun ω => fun h : History A t => positiveKraus (historyKraus (E ω) (K ω) t h)) := by
  apply measurable_pi_lambda
  intro h
  exact measurable_sqrt_gram_of_bound _ (measurable_historyKraus E K hE hK t h) (d : ℝ)
    (fun ω => historyKraus_hsSq_le (E ω) (K ω) (hiso ω) t (fun k _ => hc ω k) h)

theorem meanTraceDeviation_le_two (hd : 0 < d) (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (hE : E.conjTranspose * E = 1) (t : ℕ)
    (hc : ∀ k, k < t → CompleteAt K k) :
    meanTraceDeviation (encodedInput E) K ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) t ≤ 2 := by
  calc
    _ ≤ ∑ h : History A t, 2 * bornWeight (amplitude (encodedInput E) K t h) := by
      apply Finset.sum_le_sum
      intro h _
      exact weighted_referenceError_le_two_mass hd _
    _ = 2 := by
      rw [← Finset.mul_sum, total_bornWeight _ K t hc, encodedInput_bornWeight hd E hE]
      ring

omit [DecidableEq Q] in
theorem measurable_meanTraceDeviation (hE : Measurable E)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a)) (t : ℕ) :
    Measurable (fun ω => meanTraceDeviation (encodedInput (E ω)) (K ω)
      ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) t) := by
  unfold meanTraceDeviation
  apply Finset.measurable_sum
  intro h _
  simp only [amplitude_eq_bell_history]
  have hb : Measurable (fun B : Matrix Q (Fin d) ℂ => branch (bellCoefficient d) B) :=
    (show Continuous (fun B : Matrix Q (Fin d) ℂ => branch (bellCoefficient d) B) by
      unfold branch; fun_prop).measurable
  exact measurable_weighted_referenceError.comp'
    (hb.comp' (measurable_historyKraus E K hE hK t h))

omit [DecidableEq Q] in
private theorem positiveKraus_hermitian (C : Matrix Q (Fin d) ℂ) :
    (positiveKraus C).conjTranspose = positiveKraus C :=
  (positiveKraus_posSemidef C).isHermitian.eq

private theorem positive_infidelity_nonneg {κ : Type*} [Fintype κ]
    (hd : 0 < d) (B : κ → Mat (Fin d))
    (hh : ∀ h, (B h).conjTranspose = B h) (hcomp : ∑ h, B h ^ 2 = 1) :
    0 ≤ 1 - (Research.QuantumChannel.entanglementFidelity B).re := by
  have hp : 0 ≤ realTrace (Research.KrausAlgebra.gram B) :=
    (Complex.nonneg_iff.mp (Research.QuantumChannel.centered_gram_posSemidef B hh).trace_nonneg).1
  rw [centered_trace_budget hd B hh hcomp] at hp
  exact nonneg_of_mul_nonneg_right hp (by exact_mod_cast hd)

theorem treeInfidelity_nonneg (hd : 0 < d) (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (hE : E.conjTranspose * E = 1) (t : ℕ)
    (hc : ∀ k, k < t → CompleteAt K k) : 0 ≤ treeInfidelity E K t := by
  let B : History A t → Mat (Fin d) := fun h => positiveKraus (historyKraus (A := A) (Q := fun _ => Q) E K t h)
  have hh : ∀ h, (B h).conjTranspose = B h := by
    intro h
    dsimp only [B]
    exact positiveKraus_hermitian (Q := Q) (d := d) (historyKraus (A := A) (Q := fun _ => Q) E K t h)
  have hcomp : ∑ h : History A t, B h ^ 2 = 1 := by
    dsimp only [B]
    exact positiveKraus_complete (Q := Q) (κ := History A t) (d := d)
      (historyKraus (A := A) (Q := fun _ => Q) E K t)
      (historyKraus_complete (A := A) (Q := fun _ => Q) E K hE t hc)
  change 0 ≤ 1 - (Research.QuantumChannel.entanglementFidelity B).re
  exact positive_infidelity_nonneg hd B hh hcomp

omit [DecidableEq Q] in
theorem treeInfidelity_le_one (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (t : ℕ) : treeInfidelity E K t ≤ 1 := by
  have hp := (Complex.nonneg_iff.mp (Research.QuantumChannel.entanglementFidelity_nonneg
    (fun h : History A t => positiveKraus (historyKraus E K t h)))).1
  unfold treeInfidelity
  linarith

theorem measurable_treeInfidelity (hd : 0 < d) (hE : Measurable E)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a))
    (hiso : ∀ ω, (E ω).conjTranspose * E ω = 1)
    (hc : ∀ ω t, CompleteAt (K ω) t) (t : ℕ) :
    Measurable (fun ω => treeInfidelity (E ω) (K ω) t) := by
  have hB := measurable_positiveHistory E K hE hK hiso hc t
  have hf : Measurable (fun B : History A t → Mat (Fin d) =>
      1 - (Research.QuantumChannel.entanglementFidelity B).re) := by
    simp_rw [Research.QuantumChannel.entanglementFidelity_trace_formula hd, Complex.ofReal_re]
    apply Continuous.measurable
    unfold Matrix.trace
    fun_prop
  exact hf.comp' hB

noncomputable def treeDiamondError (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (i₀ : Fin d) (t : ℕ) : ℝ :=
  diamondError (correctedKraus (historyKraus E K t) i₀)

theorem treeDiamondError_nonneg (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (i₀ : Fin d) (t : ℕ) :
    0 ≤ treeDiamondError E K i₀ t := diamondError_nonneg _

theorem all_prefix_treeDiamondError (hd : 0 < d) (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (i₀ : Fin d) (hE : E.conjTranspose * E = 1)
    {N t : ℕ} (hc : ∀ k, k < N → CompleteAt K k) (ht : t ≤ N) :
    treeDiamondError E K i₀ t ≤ (d : ℝ) *
      meanTraceDeviation (encodedInput E) K ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N := by
  apply diamondError_le_of_uniform _ _ (mul_nonneg (Nat.cast_nonneg _) (meanTraceDeviation_nonneg _ _ _ _))
  intro a X
  have h := all_prefix_decoded_diamond_bound (A := A) (Q := fun _ => Q) hd E K i₀ hE hc ht a X
  simpa only [mul_assoc] using h

theorem treeDiamondENN_finite (hd : 0 < d) (E : Matrix Q (Fin d) ℂ)
    (K : Instrument A (fun _ => Q)) (i₀ : Fin d) (hE : E.conjTranspose * E = 1)
    (t : ℕ) (hc : ∀ k, k < t → CompleteAt K k) :
    diamondENN (correctedKraus (historyKraus E K t) i₀) ≠ ⊤ := by
  apply diamondENN_ne_top_of_uniform _
    ((d : ℝ) * meanTraceDeviation (encodedInput E) K ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) t)
    (mul_nonneg (Nat.cast_nonneg _) (meanTraceDeviation_nonneg _ _ _ _))
  intro a X
  simpa only [mul_assoc] using all_prefix_decoded_diamond_bound (A := A) (Q := fun _ => Q) hd E K i₀ hE hc le_rfl a X

theorem measurable_treeDiamondError (hE : Measurable E)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a))
    (hiso : ∀ ω, (E ω).conjTranspose * E ω = 1)
    (hc : ∀ ω t, CompleteAt (K ω) t) (i₀ : Fin d) (t : ℕ) :
    Measurable (fun ω => treeDiamondError (E ω) (K ω) i₀ t) := by
  simp only [treeDiamondError, diamondError_corrected_eq]
  exact measurable_diamondError.comp' (measurable_positiveHistory E K hE hK hiso hc t)

end RecoveryRegularity

section RawCircuit

open Research.BrickworkMasks Research.QuantumVertexRegister
open Research.QuantumBrickworkChronology Research.QuantumRawInstrument

abbrev PhysicalBasis (n q : ℕ) := Fin (2 * n) → Fin q
abbrev RawMask (n T : ℕ) := Opportunity (2 * n) T → Bool
abbrev RawGates (n T q : ℕ) := GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ
abbrev RawSchedule (n T q : ℕ) := RawMask n T × RawGates n T q

variable {n T q d : ℕ} (hn : 0 < n) (hT : 0 < T)
variable (P : Matrix (Fin d) (PhysicalBasis n q) ℂ)

/-- The original encoded Bell reference deviation, averaged only over the
actual complete raw after-layer records, for a fixed physical schedule. -/
noncomputable def rawMeanDeviation (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : ℝ :=
  meanTraceDeviation (encodedInput (haarEncoder P V))
    (rawLayerInstrument.{0} hn hT x.1 x.2) ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) t

noncomputable def rawInfidelity (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : ℝ :=
  decodedTreeInfidelity (haarEncoder P V) (rawLayerInstrument.{0} hn hT x.1 x.2) i₀ t

noncomputable def rawDiamondError (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : ℝ :=
  treeDiamondError (haarEncoder P V) (rawLayerInstrument.{0} hn hT x.1 x.2) i₀ t

theorem rawMeanDeviation_nonneg (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : 0 ≤ rawMeanDeviation hn hT P V x t :=
  meanTraceDeviation_nonneg _ _ _ _

theorem rawMeanDeviation_le_two (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ) (x : RawSchedule n T q) (t : ℕ) :
    rawMeanDeviation hn hT P V x t ≤ 2 :=
  meanTraceDeviation_le_two hd _ _ (haarEncoder_isometry P hP V) t
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k)

theorem rawInfidelity_nonneg (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : 0 ≤ rawInfidelity hn hT P i₀ V x t := by
  rw [rawInfidelity, decodedTreeInfidelity_eq hd]
  exact treeInfidelity_nonneg hd _ _ (haarEncoder_isometry P hP V) t
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k)

theorem rawInfidelity_le_one (hd : 0 < d) (i₀ : Fin d)
    (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ) (x : RawSchedule n T q) (t : ℕ) :
    rawInfidelity hn hT P i₀ V x t ≤ 1 := by
  rw [rawInfidelity, decodedTreeInfidelity_eq hd]
  exact treeInfidelity_le_one _ _ t

theorem rawInfidelity_le_terminal (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) {N t : ℕ} (ht : t ≤ N) :
    rawInfidelity hn hT P i₀ V x t ≤ rawMeanDeviation hn hT P V x N := by
  rw [rawInfidelity, decodedTreeInfidelity_eq hd]
  exact all_prefix_treeInfidelity hd _ _ (haarEncoder_isometry P hP V)
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k) ht

theorem rawDiamondError_nonneg (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : 0 ≤ rawDiamondError hn hT P i₀ V x t :=
  treeDiamondError_nonneg _ _ _ _

theorem rawDiamondError_le_terminal (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) {N t : ℕ} (ht : t ≤ N) :
    rawDiamondError hn hT P i₀ V x t ≤ (d : ℝ) * rawMeanDeviation hn hT P V x N :=
  all_prefix_treeDiamondError hd _ _ i₀ (haarEncoder_isometry P hP V)
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k) ht

theorem rawDiamondError_le_two_dim (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
    (x : RawSchedule n T q) (t : ℕ) : rawDiamondError hn hT P i₀ V x t ≤ 2 * d := by
  exact (rawDiamondError_le_terminal hn hT P hd hP i₀ V x le_rfl).trans
    (by nlinarith [rawMeanDeviation_le_two hn hT P hd hP V x t, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
variable [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]

omit P [MeasurableSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)]
    [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)] in
theorem measurable_rawLayerInstrument (σ : RawMask n T) (t : ℕ)
    (h : History (RawLayerLabel q σ) t) (a : RawLayerLabel q σ t) :
    Measurable (fun U : RawGates n T q => rawLayerInstrument.{0} hn hT σ U t h a) := by
  have he (j : ℕ) : Measurable (fun U : RawGates n T q =>
      embeddedGate (circuitBasis hn hT j) (circuitGates hn hT U j)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro l
    unfold embeddedGate circuitGates
    apply Measurable.mul _ measurable_const
    exact (continuous_unitary_entry _ _).measurable.comp'
      (measurable_pi_apply (gateAt hn hT j))
  have hm (start k : ℕ) : Measurable (fun U : RawGates n T q =>
      unitaryBlockMatrix (circuitBasis hn hT) (circuitGates hn hT U) start k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hmul : Measurable (fun p : Mat (PhysicalBasis n q) × Mat (PhysicalBasis n q) =>
          p.1 * p.2) := (show Continuous (fun p : Mat (PhysicalBasis n q) ×
            Mat (PhysicalBasis n q) => p.1 * p.2) by fun_prop).measurable
      exact hmul.comp' ((he (start + k)).prodMk ih)
  have hp : Measurable (fun B : Mat (PhysicalBasis n q) => siteProjector (rawMaskAt σ t) a * B) :=
    (show Continuous (fun B : Mat (PhysicalBasis n q) => siteProjector (rawMaskAt σ t) a * B)
      from continuous_const.matrix_mul continuous_id).measurable
  exact hp.comp' (hm _ _)

omit hn hT [MeasurableSpace (RawMask n T)] [MeasurableSingletonClass (RawMask n T)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] in
private theorem measurable_pairEncoder :
    Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q =>
      haarEncoder P p.1) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q =>
    ∑ k, P j k * p.1.val k i)
  apply Finset.measurable_sum
  intro k _
  exact measurable_const.mul ((continuous_unitary_entry k i).measurable.comp' measurable_fst)

omit hn hT P [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)] in
private theorem measurable_rawProfile (F : RawMask n T →
    Matrix.unitaryGroup (PhysicalBasis n q) ℂ → RawGates n T q → ℝ)
    (hF : ∀ σ, Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q =>
      F σ p.1 p.2)) :
    Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      F p.2.1 p.1 p.2.2) := by
  have hf : Measurable (fun p : RawMask n T ×
      (Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q) => F p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right hF
  have hp : Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      (p.2.1, (p.1, p.2.2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact hf.comp' hp

theorem measurable_rawMeanDeviation (t : ℕ) :
    Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      rawMeanDeviation hn hT P p.1 p.2 t) := by
  refine measurable_rawProfile (fun σ V U => rawMeanDeviation hn hT P V (σ, U) t) ?_
  intro σ
  exact measurable_meanTraceDeviation
    (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q => haarEncoder P p.1)
    (fun p => rawLayerInstrument.{0} hn hT σ p.2) (measurable_pairEncoder P)
    (fun k h a => (measurable_rawLayerInstrument hn hT σ k h a).comp' measurable_snd) t

theorem measurable_rawInfidelity (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (t : ℕ) :
    Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      rawInfidelity hn hT P i₀ p.1 p.2 t) := by
  refine measurable_rawProfile (fun σ V U => rawInfidelity hn hT P i₀ V (σ, U) t) ?_
  intro σ
  simp only [rawInfidelity, decodedTreeInfidelity_eq hd]
  exact measurable_treeInfidelity
    (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q => haarEncoder P p.1)
    (fun p => rawLayerInstrument.{0} hn hT σ p.2) hd (measurable_pairEncoder P)
    (fun k h a => (measurable_rawLayerInstrument hn hT σ k h a).comp' measurable_snd)
    (fun p => haarEncoder_isometry P hP p.1)
    (fun p k => rawLayerInstrument_complete hn hT σ p.2 k) t

theorem measurable_rawDiamondError (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (t : ℕ) :
    Measurable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      rawDiamondError hn hT P i₀ p.1 p.2 t) := by
  refine measurable_rawProfile (fun σ V U => rawDiamondError hn hT P i₀ V (σ, U) t) ?_
  intro σ
  exact measurable_treeDiamondError
    (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawGates n T q => haarEncoder P p.1)
    (fun p => rawLayerInstrument.{0} hn hT σ p.2) (measurable_pairEncoder P)
    (fun k h a => (measurable_rawLayerInstrument hn hT σ k h a).comp' measurable_snd)
    (fun p => haarEncoder_isometry P hP p.1)
    (fun p k => rawLayerInstrument_complete hn hT σ p.2 k) i₀ t

variable (ν : Measure (Matrix.unitaryGroup (PhysicalBasis n q) ℂ)) [IsProbabilityMeasure ν]
variable (μ : Measure (RawSchedule n T q)) [IsProbabilityMeasure μ]

theorem integrable_rawMeanDeviation (hd : 0 < d) (hP : P * P.conjTranspose = 1) (t : ℕ) :
    Integrable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      rawMeanDeviation hn hT P p.1 p.2 t) (ν.prod μ) := by
  apply (integrable_const (2 : ℝ)).mono' (measurable_rawMeanDeviation hn hT P t).aestronglyMeasurable
  filter_upwards [] with p
  rw [Real.norm_of_nonneg (rawMeanDeviation_nonneg hn hT P p.1 p.2 t)]
  exact rawMeanDeviation_le_two hn hT P hd hP p.1 p.2 t

theorem integrable_rawInfidelity (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (t : ℕ) :
    Integrable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      rawInfidelity hn hT P i₀ p.1 p.2 t) (ν.prod μ) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_rawInfidelity hn hT P hd hP i₀ t).aestronglyMeasurable
  filter_upwards [] with p
  rw [Real.norm_of_nonneg (rawInfidelity_nonneg hn hT P hd hP i₀ p.1 p.2 t)]
  exact rawInfidelity_le_one hn hT P hd i₀ p.1 p.2 t

theorem integrable_rawDiamondError (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (t : ℕ) :
    Integrable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
      rawDiamondError hn hT P i₀ p.1 p.2 t) (ν.prod μ) := by
  apply (integrable_const (2 * (d : ℝ))).mono'
    (measurable_rawDiamondError hn hT P hP i₀ t).aestronglyMeasurable
  filter_upwards [] with p
  rw [Real.norm_of_nonneg (rawDiamondError_nonneg hn hT P i₀ p.1 p.2 t)]
  exact rawDiamondError_le_two_dim hn hT P hd hP i₀ p.1 p.2 t

/-- A single encoder is selected before the raw mask, gates, and records.
The genuine recovered infidelity and half-diamond maximum are taken before
averaging schedules. Their regularity and both conversion bounds are proved.
The terminal numerical budget is the remaining global-estimate interface. -/
theorem exists_raw_encoder_all_prefixes (hd : 0 < d) (hP : P * P.conjTranspose = 1)
    (i₀ : Fin d) (ε : ℝ)
    (hbudget : (∫ p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q,
      rawMeanDeviation hn hT P p.1 p.2 T ∂ν.prod μ) ≤ ε) :
    ∃ V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ,
      (haarEncoder P V).conjTranspose * haarEncoder P V = 1 ∧
      Integrable (fun x => rawMeanDeviation hn hT P V x T) μ ∧
      (∫ x, rawMeanDeviation hn hT P V x T ∂μ) ≤ ε ∧
      Integrable (fun x => Research.ScheduleSelection.prefixMax T
        (rawInfidelity hn hT P i₀ V x)) μ ∧
      (∫ x, Research.ScheduleSelection.prefixMax T (rawInfidelity hn hT P i₀ V x) ∂μ) ≤ ε ∧
      Integrable (fun x => Research.ScheduleSelection.prefixMax T
        (rawDiamondError hn hT P i₀ V x)) μ ∧
      (∫ x, Research.ScheduleSelection.prefixMax T (rawDiamondError hn hT P i₀ V x) ∂μ) ≤ (d : ℝ) * ε := by
  let f : Bool → Matrix.unitaryGroup (PhysicalBasis n q) ℂ → RawSchedule n T q → ℕ → ℝ :=
    fun b => if b then rawDiamondError hn hT P i₀ else rawInfidelity hn hT P i₀
  let factor : Bool → ℝ := fun b => if b then d else 1
  have hf (b : Bool) (t : ℕ) (_ht : t ≤ T) :
      Integrable (fun p : Matrix.unitaryGroup (PhysicalBasis n q) ℂ × RawSchedule n T q =>
        f b p.1 p.2 t) (ν.prod μ) := by
    cases b
    · exact integrable_rawInfidelity hn hT P ν μ hd hP i₀ t
    · exact integrable_rawDiamondError hn hT P ν μ hd hP i₀ t
  have hfactor (b : Bool) : 0 ≤ factor b := by cases b <;> dsimp [factor] <;> positivity
  have hpoint (b : Bool) (V : Matrix.unitaryGroup (PhysicalBasis n q) ℂ)
      (x : RawSchedule n T q) (t : ℕ) (ht : t ≤ T) :
      f b V x t ≤ factor b * rawMeanDeviation hn hT P V x T := by
    cases b
    · simpa only [f, factor, Bool.false_eq_true, if_false, one_mul] using
        rawInfidelity_le_terminal hn hT P hd hP i₀ V x ht
    · exact rawDiamondError_le_terminal hn hT P hd hP i₀ V x ht
  obtain ⟨V, hInt, hMean, hErrors⟩ :=
    Research.ScheduleSelection.exists_single_encoder_for_prefix_family hfactor
      (integrable_rawMeanDeviation hn hT P ν μ hd hP T) hf hbudget hpoint
  have hfalse := hErrors false
  have htrue := hErrors true
  simp only [f, factor, Bool.false_eq_true, if_false, one_mul] at hfalse
  simp only [f, factor, if_true] at htrue
  exact ⟨V, haarEncoder_isometry P hP V, hInt, hMean, hfalse.1, hfalse.2, htrue.1, htrue.2⟩

end RawCircuit

end Research.QuantumEncoderSelection
