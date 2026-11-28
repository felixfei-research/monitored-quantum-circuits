import Research.QuantumTraceNorm
import Research.HaarBornLaw
import Research.QuantumPrefix

/-!
# Actual Schatten-one deviation on the physical Born record tree

The reference matrices here are the normalized Gram matrices of the actual
branch amplitudes. Their norm is `Re Tr sqrt(A†A)`. Finite convexity follows
from the proved Hermitian trace-norm triangle inequality, and the existing
Born conservation law supplies the conditional barycenter. No choice of an
abstract norm representation or independent martingale premise is needed.
-/

namespace Research.QuantumTracePrefix

open scoped BigOperators Matrix
open Research.BornConservation Research.InstrumentTree
open Research.QuantumCutCore Research.QuantumTraceNorm

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem normalizedReference_isHermitian {Q : Type*} [Fintype Q]
    (C : Matrix R Q ℂ) : (normalizedReference C).IsHermitian := by
  simp [normalizedReference, reference, Matrix.IsHermitian,
    Matrix.conjTranspose_mul]

omit [Fintype R] [DecidableEq R] in
private theorem real_smul_hermitian (c : ℝ) (A : Matrix R R ℂ)
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Convexity in the genuine trace norm for finite Hermitian reference states. -/
theorem traceNorm_barycenter_sub_le {I : Type*} [Fintype I]
    (p : I → ℝ) (ρ : I → Matrix R R ℂ) (c : Matrix R R ℂ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (hρ : ∀ i, (ρ i).IsHermitian) (hc : c.IsHermitian) :
    traceNorm ((∑ i, p i • ρ i) - c) ≤
      ∑ i, p i * traceNorm (ρ i - c) := by
  have hsum : (∑ i, p i • (ρ i - c)) = (∑ i, p i • ρ i) - c := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hpsum, one_smul]
  rw [← hsum]
  calc
    _ ≤ ∑ i, traceNorm (p i • (ρ i - c)) :=
      traceNorm_sum_le Finset.univ _
        (fun i _ => real_smul_hermitian _ _ ((hρ i).sub hc))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [traceNorm_real_smul, abs_of_nonneg (hp i)]

/-- A complete physical instrument increases the Born mean Schatten-one
deviation. Impossible records remain in the sum with their zero weight. -/
theorem instrument_mean_trace_deviation
    {Q₀ Q₁ H : Type*} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [Fintype H]
    (C : Matrix R Q₀ ℂ) (K : H → Matrix Q₁ Q₀ ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1)
    (c : Matrix R R ℂ) (hc : c.IsHermitian) :
    bornWeight C * traceNorm (normalizedReference C - c) ≤
      ∑ h, bornWeight (branch C (K h)) *
        traceNorm (normalizedReference (branch C (K h)) - c) := by
  by_cases hC : bornWeight C = 0
  · rw [hC, zero_mul]
    exact Finset.sum_nonneg fun h _ =>
      mul_nonneg (bornWeight_nonneg _) (traceNorm_nonneg _)
  · let p : H → ℝ := fun h => bornWeight (branch C (K h)) / bornWeight C
    have hp : ∀ h, 0 ≤ p h := fun h => conditionalBornWeight_nonneg C (K h)
    have hpsum : ∑ h, p h = 1 := sum_conditionalBornWeight C K hcomplete hC
    have hbary : (∑ h, p h • normalizedReference (branch C (K h))) =
        normalizedReference C := conditional_reference_barycenter C K hcomplete
    have hnorm := traceNorm_barycenter_sub_le p
      (fun h => normalizedReference (branch C (K h))) c hp hpsum
      (fun _ => normalizedReference_isHermitian _) hc
    rw [hbary] at hnorm
    calc
      _ ≤ bornWeight C * (∑ h, p h *
          traceNorm (normalizedReference (branch C (K h)) - c)) :=
        mul_le_mul_of_nonneg_left hnorm (bornWeight_nonneg C)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        dsimp only [p]
        rw [← mul_assoc, mul_comm (bornWeight C), div_mul_cancel₀ _ hC]

variable {A Q : ℕ → Type*}
variable [∀ n, Fintype (A n)] [∀ n, Fintype (Q n)]

noncomputable def meanTraceDeviation (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (c : Matrix R R ℂ) (n : ℕ) : ℝ :=
  ∑ h : History A n, bornWeight (amplitude C K n h) *
    traceNorm (normalizedReference (amplitude C K n h) - c)

theorem meanTraceDeviation_nonneg (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (c : Matrix R R ℂ) (n : ℕ) : 0 ≤ meanTraceDeviation C K c n := by
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (bornWeight_nonneg _) (traceNorm_nonneg _)

variable [∀ n, DecidableEq (Q n)]

set_option maxHeartbeats 1200000 in
theorem meanTraceDeviation_step (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (c : Matrix R R ℂ) (hc : c.IsHermitian) (n : ℕ)
    (hcomplete : CompleteAt K n) :
    meanTraceDeviation C K c n ≤ meanTraceDeviation C K c (n + 1) := by
  unfold meanTraceDeviation
  calc
    _ ≤ ∑ h : History A n, ∑ a : A n,
        bornWeight (branch (amplitude C K n h) (K n h a)) *
          traceNorm (normalizedReference (branch (amplitude C K n h) (K n h a)) - c) := by
      apply Finset.sum_le_sum
      intro h _
      exact instrument_mean_trace_deviation (R := R) (Q₀ := Q n) (Q₁ := Q (n + 1))
        (H := A n) (amplitude C K n h) (K n h)
        (hcomplete h) c hc
    _ = _ := (Fintype.sum_prod_type
      (fun h : History A n × A n =>
        bornWeight (branch (amplitude C K n h.1) (K n h.1 h.2)) *
          traceNorm (normalizedReference (branch (amplitude C K n h.1) (K n h.1 h.2)) - c))).symm

/-- Terminal control for every physical prefix, in the actual trace norm. -/
theorem all_prefix_meanTraceDeviation (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (c : Matrix R R ℂ) (hc : c.IsHermitian) {N t : ℕ}
    (hcomplete : ∀ n, n < N → CompleteAt K n) (ht : t ≤ N) :
    meanTraceDeviation C K c t ≤ meanTraceDeviation C K c N :=
  Research.PrefixControl.prefix_le_terminal
    (fun n hn => meanTraceDeviation_step C K c hc n (hcomplete n hn)) ht

/-- On a complete actual tree, the prefix maximum equals the terminal
Born-record mean deviation, rather than requiring an extra maximal bound. -/
theorem prefixMax_meanTraceDeviation (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (c : Matrix R R ℂ) (hc : c.IsHermitian) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    Research.ScheduleSelection.prefixMax N (meanTraceDeviation C K c) =
      meanTraceDeviation C K c N := by
  apply le_antisymm
  · exact Research.ScheduleSelection.prefixMax_le_iff.mpr
      (fun _ ht => all_prefix_meanTraceDeviation C K c hc hcomplete ht)
  · exact Research.ScheduleSelection.le_prefixMax le_rfl

set_option maxHeartbeats 1200000 in
/-- The projected-unitary matrices from the Haar--Born construction satisfy
the prefix theorem directly. Completeness is derived from these gates and
their selected projectors, without a transition or norm-representation input. -/
theorem physical_circuit_all_prefix_traceDeviation
    {q : ℕ} {Q₀ S : Type*} [Fintype Q₀] [Fintype S]
    [DecidableEq Q₀] [DecidableEq S]
    (η : ℕ → Bool × Bool) (e : ℕ → Q₀ ≃ Research.HaarChoiCore.Pair q × S)
    (U : ℕ → Research.HaarChoiCore.Gate q) (ψ : Matrix R Q₀ ℂ)
    (c : Matrix R R ℂ) (hc : c.IsHermitian) {N t : ℕ}
    (hU : ∀ n, n < N → (U n)ᴴ * U n = 1) (ht : t ≤ N) :
    meanTraceDeviation ψ (Research.HaarBornLaw.physicalInstrument η e U) c t ≤
      meanTraceDeviation ψ (Research.HaarBornLaw.physicalInstrument η e U) c N := by
  exact all_prefix_meanTraceDeviation
    (A := fun n => Research.HaarBornLaw.SlotLabel q (η n).1 ×
      Research.HaarBornLaw.SlotLabel q (η n).2) (Q := fun _ => Q₀) ψ
    (Research.HaarBornLaw.physicalInstrument η e U) c hc
    (fun n hn => Research.HaarBornLaw.physicalInstrument_completeAt η e U n (hU n hn)) ht

end Research.QuantumTracePrefix
