import Research.BornConservation
import Research.PrefixControl
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Actual finite Born record trees and prefix control

Histories are recursively nested products of finite outcome spaces. Branch
amplitudes are computed by the actual history-dependent Kraus matrices.
Their squared coefficient norms supply the weights; conditional barycenters
are derived from Kraus completeness, rather than assumed.

The deviation is measured after a supplied real-linear map into a real normed
space. In particular the map may be a real-linear embedding. This file never
identifies mathlib's default matrix norm with the quantum trace norm.

Source: monitored-circuit manuscript, module 09_encoding_recovery.tex,
the fixed-schedule Born-record argument preceding sc:eq:prefixfidelity.
-/

namespace Research.InstrumentTree

open scoped BigOperators Matrix
open BornConservation

/-- A length-zero record has one history. Each new outcome extends the entire
previous record, so histories at distinct depths have distinct finite types. -/
def History (A : ℕ → Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => History A n × A n

instance historyFintype (A : ℕ → Type*) [∀ n, Fintype (A n)] :
    (n : ℕ) → Fintype (History A n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
    letI : Fintype (History A n) := historyFintype A n
    inferInstanceAs (Fintype (History A n × A n))

/-- A local instrument can depend on the full preceding outcome record.
The quantum-system dimension and outcome space may change with depth. -/
abbrev Instrument (A Q : ℕ → Type*) :=
  (n : ℕ) → History A n → A n → Matrix (Q (n + 1)) (Q n) ℂ

variable {A Q : ℕ → Type*} {R E : Type*}
variable [∀ n, Fintype (A n)] [∀ n, Fintype (Q n)]

/-- Actual amplitudes at every finite record, with the same transpose
convention as `BornConservation.branch`. -/
def amplitude (C : Matrix R (Q 0) ℂ) (K : Instrument A Q) :
    (n : ℕ) → History A n → Matrix R (Q n) ℂ
  | 0, _ => C
  | n + 1, (h, a) => branch (amplitude C K n h) (K n h a)

/-- The only local physical hypothesis is ordinary Kraus completeness. -/
def CompleteAt [∀ n, DecidableEq (Q n)] (K : Instrument A Q) (n : ℕ) : Prop :=
  ∀ h, ∑ a, (K n h a)ᴴ * K n h a = 1

variable [Fintype R] [∀ n, DecidableEq (Q n)]

/-- Squared-amplitude weights are conserved through every finite depth.
Completeness is needed only at the preceding depths. -/
theorem total_bornWeight (C : Matrix R (Q 0) ℂ) (K : Instrument A Q) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    (∑ h : History A N, bornWeight (amplitude C K N h)) = bornWeight C := by
  revert hcomplete
  induction N with
  | zero =>
    intro _
    simp [History, amplitude]
  | succ N ih =>
    intro hcomplete
    have hprev : ∀ n, n < N → CompleteAt K n :=
      fun n hn => hcomplete n (Nat.lt_trans hn (Nat.lt_succ_self N))
    calc
      (∑ h : History A (N + 1), bornWeight (amplitude C K (N + 1) h)) =
          ∑ h : History A N, ∑ a : A N,
            bornWeight (branch (amplitude C K N h) (K N h a)) := by
        exact Fintype.sum_prod_type _
      _ = ∑ h : History A N, bornWeight (amplitude C K N h) := by
        apply Finset.sum_congr rfl
        intro h _
        exact sum_bornWeight_branch (amplitude C K N h) (K N h)
          (hcomplete N (Nat.lt_succ_self N) h)
      _ = bornWeight C := ih hprev

/-- In particular, normalized input generates normalized probabilities on the
full record space at each depth, without deleting impossible records. -/
theorem tree_probability (C : Matrix R (Q 0) ℂ) (K : Instrument A Q) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) (hC : bornWeight C = 1) :
    (∀ h : History A N, 0 ≤ bornWeight (amplitude C K N h)) ∧
      (∑ h : History A N, bornWeight (amplitude C K N h)) = 1 := by
  exact ⟨fun h => bornWeight_nonneg _, (total_bornWeight C K N hcomplete).trans hC⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complete actual instrument increases the weighted mean norm deviation
of normalized references after any chosen real-linear map. -/
theorem instrument_mean_norm_deviation
    {Q₀ Q₁ H : Type*} [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [Fintype H]
    (C : Matrix R Q₀ ℂ) (K : H → Matrix Q₁ Q₀ ℂ)
    (hcomplete : ∑ h, (K h)ᴴ * K h = 1)
    (L : Matrix R R ℂ →ₗ[ℝ] E) (c : E) :
    bornWeight C * ‖L (normalizedReference C) - c‖ ≤
      ∑ h, bornWeight (branch C (K h)) * ‖L (normalizedReference (branch C (K h))) - c‖ := by
  by_cases hC : bornWeight C = 0
  · rw [hC, zero_mul]
    exact Finset.sum_nonneg fun h _ => mul_nonneg (bornWeight_nonneg _) (norm_nonneg _)
  · let p : H → ℝ := fun h => bornWeight (branch C (K h)) / bornWeight C
    have hp : ∀ h, 0 ≤ p h := fun h => conditionalBornWeight_nonneg C (K h)
    have hpsum : ∑ h, p h = 1 := sum_conditionalBornWeight C K hcomplete hC
    have hmatrix : (∑ h, p h • normalizedReference (branch C (K h))) =
        normalizedReference C := conditional_reference_barycenter C K hcomplete
    have hbary : (∑ h, p h • L (normalizedReference (branch C (K h)))) =
        L (normalizedReference C) := by
      simpa only [map_sum, map_smul] using congrArg L hmatrix
    have hnorm := PrefixControl.norm_barycenter_sub_le
      (x := fun h => L (normalizedReference (branch C (K h)))) (c := c) hp hpsum
    rw [hbary] at hnorm
    calc
      bornWeight C * ‖L (normalizedReference C) - c‖ ≤
          bornWeight C * (∑ h, p h * ‖L (normalizedReference (branch C (K h))) - c‖) :=
        mul_le_mul_of_nonneg_left hnorm (bornWeight_nonneg C)
      _ = ∑ h, bornWeight (branch C (K h)) *
          ‖L (normalizedReference (branch C (K h))) - c‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        dsimp only [p]
        rw [← mul_assoc, mul_comm (bornWeight C), div_mul_cancel₀ _ hC]

/-- The true Born-record average at a specified depth. The center is fixed in
the target normed space, e.g. the image of the maximally mixed reference. -/
noncomputable def meanNormDeviation (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (L : Matrix R R ℂ →ₗ[ℝ] E) (c : E) (n : ℕ) : ℝ :=
  ∑ h : History A n, bornWeight (amplitude C K n h) *
    ‖L (normalizedReference (amplitude C K n h)) - c‖

/-- One-step monotonicity on the actual record tree follows from the local
Kraus conditions, with no separately assumed transition or barycenter law. -/
theorem meanNormDeviation_step (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (L : Matrix R R ℂ →ₗ[ℝ] E) (c : E) (n : ℕ) (hcomplete : CompleteAt K n) :
    meanNormDeviation C K L c n ≤ meanNormDeviation C K L c (n + 1) := by
  unfold meanNormDeviation
  calc
    (∑ h : History A n, bornWeight (amplitude C K n h) *
        ‖L (normalizedReference (amplitude C K n h)) - c‖) ≤
        ∑ h : History A n, ∑ a : A n, bornWeight (branch (amplitude C K n h) (K n h a)) *
          ‖L (normalizedReference (branch (amplitude C K n h) (K n h a))) - c‖ := by
      apply Finset.sum_le_sum
      intro h _
      exact instrument_mean_norm_deviation (amplitude C K n h) (K n h) (hcomplete h) L c
    _ = ∑ h : History A (n + 1), bornWeight (amplitude C K (n + 1) h) *
        ‖L (normalizedReference (amplitude C K (n + 1) h)) - c‖ := by
      symm
      exact Fintype.sum_prod_type _

/-- Every prefix is controlled by the terminal mean deviation for an actual
history-dependent instrument tree. Completeness is used only through the
chosen finite horizon. -/
theorem all_prefix_meanNormDeviation (C : Matrix R (Q 0) ℂ) (K : Instrument A Q)
    (L : Matrix R R ℂ →ₗ[ℝ] E) (c : E) {N t : ℕ}
    (hcomplete : ∀ n, n < N → CompleteAt K n) (ht : t ≤ N) :
    meanNormDeviation C K L c t ≤ meanNormDeviation C K L c N := by
  exact PrefixControl.prefix_le_terminal
    (fun n hn => meanNormDeviation_step C K L c n (hcomplete n hn)) ht

end Research.InstrumentTree
