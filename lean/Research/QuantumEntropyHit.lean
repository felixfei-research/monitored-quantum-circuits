import Research.QuantumReferencePurification
import Research.QuantumMinEntropy

/-!
# The actual min-entropy hitting event, including zero Born ancestors

The real logarithm is only converted to an eigenvalue threshold on
positive-mass histories. Completeness forces every ancestor of such a
history to have positive mass. All zero terminal branches remain in the
finite event sum and contribute exactly zero.
-/

namespace Research.QuantumEntropyHit

open scoped BigOperators Matrix
open MeasureTheory
open Research.BornConservation Research.InstrumentTree Research.QuantumCutCore
open Research.QuantumReferencePurification Research.QuantumPurification
open Research.QuantumMinEntropy Research.QuantumSpectralBorn Research.QuantumEncoderLaw

variable {A : ℕ → Type*} [∀ t, Fintype (A t)]

/-- The strict min-entropy crossing event at some prefix, written
recursively on the same complete physical history tree. -/
def hasEntropyHit (x : (t : ℕ) → History A t → ℝ) (c : ℝ) :
    (t : ℕ) → History A t → Prop
  | 0, h => -Real.log (x 0 h) < c
  | t + 1, (h, a) => hasEntropyHit x c t h ∨ -Real.log (x (t + 1) (h, a)) < c

variable {R : Type*} [Fintype R] [DecidableEq R]
variable {S : ℕ → Type*} [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)]

noncomputable def entropyHitProbability (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (c : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ h : History A N,
    if hasEntropyHit (referenceTrajectoryLargest C K) c N h then bornWeight (amplitude C K N h) else 0

/-- A nonzero physical Born branch has a strictly positive actual largest
normalized reference eigenvalue. -/
theorem referenceLargest_pos {Q : Type*} [Fintype Q]
    (hR : 0 < Fintype.card R) (C : Matrix R Q ℂ) (hC : 0 < bornWeight C) :
    0 < referenceLargest C := by
  apply conditional_top_one_pos hR C.transpose
  rw [hsSq_transpose]
  exact ne_of_gt hC

omit [DecidableEq R] in
/-- A child cannot carry more true Born mass than its parent under a
complete physical instrument. In particular, positive children cannot
have zero-mass ancestors. -/
theorem child_bornWeight_le_parent (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (t : ℕ) (hc : CompleteAt K t) (h : History A t) (a : A t) :
    bornWeight (amplitude C K (t + 1) (h, a)) ≤ bornWeight (amplitude C K t h) := by
  calc
    _ ≤ ∑ b : A t, bornWeight (branch (amplitude C K t h) (K t h b)) :=
      Finset.single_le_sum (fun b _ => bornWeight_nonneg _) (Finset.mem_univ a)
    _ = _ := sum_bornWeight_branch (amplitude C K t h) (K t h) (hc h)

private theorem exp_threshold_of_entropy_lt {x c : ℝ} (hx : 0 < x)
    (h : -Real.log x < c) : Real.exp (-c) ≤ x := by
  apply le_of_lt
  apply (Real.lt_log_iff_exp_lt hx).mp
  linarith

/-- The entropy event implies the eigenvalue event on every terminal
history of positive Born mass. This is deliberately not asserted on
impossible histories, where the real logarithm convention differs. -/
theorem entropyHit_implies_referenceHit (hR : 0 < Fintype.card R)
    (C : Matrix R (S 0) ℂ) (K : Instrument A S) (c : ℝ) (N : ℕ)
    (hcomplete : ∀ t, t < N → CompleteAt K t) :
    ∀ h : History A N, 0 < bornWeight (amplitude C K N h) →
      hasEntropyHit (referenceTrajectoryLargest C K) c N h →
      hasHit (referenceTrajectoryLargest C K) (Real.exp (-c)) N h := by
  revert hcomplete
  induction N with
  | zero =>
    intro _ h hp hh
    exact exp_threshold_of_entropy_lt (referenceLargest_pos hR _ hp) hh
  | succ t ih =>
    intro hc h hp hh
    rcases h with ⟨h, a⟩
    rcases hh with hh | hh
    · apply Or.inl
      exact ih (fun k hk => hc k (by omega)) h
        (hp.trans_le (child_bornWeight_le_parent C K t (hc t (Nat.lt_succ_self t)) h a)) hh
    · exact Or.inr (exp_threshold_of_entropy_lt (referenceLargest_pos hR _ hp) hh)

/-- Exact original min-entropy event mass is bounded by the true reference
maximum event. Zero terminal branches and zero ancestors are handled
inside the finite Born sum, without a conditional-probability premise. -/
theorem entropyHitProbability_le_referenceHitProbability (hR : 0 < Fintype.card R)
    (C : Matrix R (S 0) ℂ) (K : Instrument A S) (c : ℝ) (N : ℕ)
    (hcomplete : ∀ t, t < N → CompleteAt K t) :
    entropyHitProbability C K c N ≤ referenceHitProbability C K (Real.exp (-c)) N := by
  classical
  unfold entropyHitProbability referenceHitProbability hitMass
  apply Finset.sum_le_sum
  intro h _
  by_cases hp : bornWeight (amplitude C K N h) = 0
  · simp only [hp, ite_self]
    exact le_rfl
  · have hp' : 0 < bornWeight (amplitude C K N h) :=
      lt_of_le_of_ne (bornWeight_nonneg _) (Ne.symm hp)
    by_cases hh : hasEntropyHit (referenceTrajectoryLargest C K) c N h
    · rw [if_pos hh, if_pos (entropyHit_implies_referenceHit hR C K c N hcomplete h hp' hh)]
    · rw [if_neg hh]
      split_ifs
      · exact bornWeight_nonneg _
      · rfl

/-- The original strict entropy event obeys the finite-horizon maximal
bound with no union-bound factor in the number of times. -/
theorem entropyHitProbability_le_terminal (hR : 0 < Fintype.card R)
    (C : Matrix R (S 0) ℂ) (K : Instrument A S) (c : ℝ) (N : ℕ)
    (hcomplete : ∀ t, t < N → CompleteAt K t) :
    entropyHitProbability C K c N ≤
      (∑ h : History A N, bornWeight (amplitude C K N h) *
        referenceLargest (amplitude C K N h)) / Real.exp (-c) :=
  (entropyHitProbability_le_referenceHitProbability hR C K c N hcomplete).trans
    (reference_hit_probability_le C K (Real.exp_pos _) N hcomplete)

omit [∀ t, DecidableEq (S t)] in
theorem entropyHitProbability_nonneg (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (c : ℝ) (N : ℕ) : 0 ≤ entropyHitProbability C K c N := by
  classical
  unfold entropyHitProbability
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · exact bornWeight_nonneg _
  · rfl

theorem entropyHitProbability_le_mass (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (c : ℝ) (N : ℕ) (hcomplete : ∀ t, t < N → CompleteAt K t) :
    entropyHitProbability C K c N ≤ bornWeight C := by
  classical
  calc
    _ ≤ ∑ h : History A N, bornWeight (amplitude C K N h) := by
      unfold entropyHitProbability
      apply Finset.sum_le_sum
      intro h _
      split_ifs
      · rfl
      · exact bornWeight_nonneg _
    _ = _ := total_bornWeight C K N hcomplete

section Regularity

variable {Ω : Type*} [MeasurableSpace Ω]

omit [∀ t, Fintype (A t)] [∀ t, DecidableEq (S t)] [DecidableEq R] in
theorem measurable_amplitude (C : Ω → Matrix R (S 0) ℂ) (K : Ω → Instrument A S)
    (hC : Measurable C) (hK : ∀ t h a, Measurable (fun ω => K ω t h a))
    (t : ℕ) (h : History A t) : Measurable (fun ω => amplitude (C ω) (K ω) t h) := by
  induction t with
  | zero => exact hC
  | succ t ih =>
    rcases h with ⟨h, a⟩
    have hm : Measurable (fun p : Matrix R (S t) ℂ × Matrix (S (t + 1)) (S t) ℂ =>
        branch p.1 p.2) := (show Continuous
          (fun p : Matrix R (S t) ℂ × Matrix (S (t + 1)) (S t) ℂ => branch p.1 p.2) by
            unfold branch; fun_prop).measurable
    exact hm.comp' ((ih h).prodMk (hK t h a))

omit [Fintype R] [DecidableEq R] [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)]
    [∀ t, Fintype (A t)] in
theorem measurableSet_hasEntropyHit
    (x : Ω → (t : ℕ) → History A t → ℝ)
    (hx : ∀ t h, Measurable (fun ω => x ω t h)) (c : ℝ) (t : ℕ) (h : History A t) :
    MeasurableSet {ω | hasEntropyHit (x ω) c t h} := by
  induction t with
  | zero => exact measurableSet_lt ((hx 0 h).log.neg) measurable_const
  | succ t ih =>
    rcases h with ⟨h, a⟩
    exact (ih h).union (measurableSet_lt ((hx (t + 1) (h, a)).log.neg) measurable_const)

omit [∀ t, DecidableEq (S t)] in
theorem measurable_entropyHitProbability
    (C : Ω → Matrix R (S 0) ℂ) (K : Ω → Instrument A S)
    (hC : Measurable C) (hK : ∀ t h a, Measurable (fun ω => K ω t h a))
    (c : ℝ) (N : ℕ) : Measurable (fun ω => entropyHitProbability (C ω) (K ω) c N) := by
  classical
  unfold entropyHitProbability
  apply Finset.measurable_sum
  intro h _
  have hs := measurableSet_hasEntropyHit
    (fun ω => referenceTrajectoryLargest (C ω) (K ω))
    (fun t h => measurable_referenceLargest.comp' (measurable_amplitude C K hC hK t h)) c N h
  have hw : Measurable (fun ω => bornWeight (amplitude (C ω) (K ω) N h)) :=
    Research.QuantumTensorization.measurable_hsSq.comp' (measurable_amplitude C K hC hK N h)
  exact hw.ite hs measurable_const

theorem integrable_entropyHitProbability (μ : Measure Ω) [IsFiniteMeasure μ]
    (C : Ω → Matrix R (S 0) ℂ) (K : Ω → Instrument A S)
    (hC : Measurable C) (hK : ∀ t h a, Measurable (fun ω => K ω t h a))
    (c : ℝ) (N : ℕ) (hc : ∀ ω t, t < N → CompleteAt (K ω) t)
    (hunit : ∀ ω, bornWeight (C ω) = 1) :
    Integrable (fun ω => entropyHitProbability (C ω) (K ω) c N) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_entropyHitProbability C K hC hK c N).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (entropyHitProbability_nonneg _ _ _ _)]
  exact (entropyHitProbability_le_mass (C ω) (K ω) c N (hc ω)).trans_eq (hunit ω)

end Regularity

end Research.QuantumEntropyHit
