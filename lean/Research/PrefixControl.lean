import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Finite conditional barycenters and control of all time prefixes

This module proves the norm-convexity part of the Born martingale argument.
The state space is any real normed vector space. Identifying that norm with
the trace norm of reference density matrices is a separate mathematical step.
-/

namespace Research.PrefixControl

open scoped BigOperators

noncomputable def meanDeviation {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] (w : ι → ℝ) (x : ι → E) (c : E) : ℝ :=
  ∑ i, w i * ‖x i - c‖

/-- A conditional barycenter cannot have larger deviation than the conditional
mean deviation of its children. -/
theorem norm_barycenter_sub_le
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ι → ℝ} {x : ι → E} {c : E}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ‖(∑ i, w i • x i) - c‖ ≤ ∑ i, w i * ‖x i - c‖ := by
  have hcenter : (∑ i, w i • x i) - c = ∑ i, w i • (x i - c) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [hcenter]
  calc
    ‖∑ i, w i • (x i - c)‖ ≤ ∑ i, ‖w i • (x i - c)‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖x i - c‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]

/-- A nonnegative row-stochastic transition preserves probability weights. -/
theorem transition_preserves_probability
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι → ℝ} {v : κ → ℝ} {p : ι → κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hp : ∀ i j, 0 ≤ p i j) (hpsum : ∀ i, ∑ j, p i j = 1)
    (hv : ∀ j, v j = ∑ i, w i * p i j) :
    (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 := by
  constructor
  · intro j
    rw [hv j]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hp i j))
  · calc
      ∑ j, v j = ∑ i, w i * (∑ j, p i j) := by
        simp_rw [hv, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = 1 := by simpa only [hpsum, mul_one] using hwsum

/-- Norm deviation increases in expectation under a finite martingale step.
The record spaces before and after the step may differ. -/
theorem finite_barycentric_step
    {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ι → ℝ} {v : κ → ℝ} {p : ι → κ → ℝ}
    {x : ι → E} {y : κ → E} {c : E}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, 0 ≤ p i j)
    (hpsum : ∀ i, w i ≠ 0 → ∑ j, p i j = 1)
    (hv : ∀ j, v j = ∑ i, w i * p i j)
    (hx : ∀ i, w i ≠ 0 → x i = ∑ j, p i j • y j) :
    meanDeviation w x c ≤ meanDeviation v y c := by
  unfold meanDeviation
  calc
    ∑ i, w i * ‖x i - c‖ ≤ ∑ i, w i * (∑ j, p i j * ‖y j - c‖) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hwi : w i = 0
      · simp only [hwi, zero_mul, le_refl]
      · apply mul_le_mul_of_nonneg_left _ (hw i)
        rw [hx i hwi]
        exact norm_barycenter_sub_le (hp i) (hpsum i hwi)
    _ = ∑ j, (∑ i, w i * p i j) * ‖y j - c‖ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ j, v j * ‖y j - c‖ := by simp only [hv]

/-- Monotonicity is needed only up to the fixed finite horizon. -/
theorem prefix_le_terminal
    {f : ℕ → ℝ} {H t : ℕ}
    (hstep : ∀ n, n < H → f n ≤ f (n + 1)) (ht : t ≤ H) :
    f t ≤ f H := by
  have hle : ∀ u, t ≤ u → u ≤ H → f t ≤ f u := by
    intro u htu
    induction u, htu using Nat.le_induction with
    | base =>
        intro _
        exact le_rfl
    | succ n htn ih =>
        intro hnH
        exact (ih (Nat.le_of_succ_le hnH)).trans (hstep n (Nat.lt_of_succ_le hnH))
  exact hle H ht le_rfl

/-- For an actual finite transition system with conditional-barycenter states,
every prefix mean deviation is bounded by the terminal mean deviation.
No factor proportional to the number of prefixes appears. -/
theorem finite_martingale_prefix_control
    {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : (t : ℕ) → Ω t → ℝ}
    {p : (t : ℕ) → Ω t → Ω (t + 1) → ℝ}
    {x : (t : ℕ) → Ω t → E} {c : E} {H t : ℕ}
    (hw : ∀ n, n < H → ∀ i, 0 ≤ w n i)
    (hp : ∀ n, n < H → ∀ i j, 0 ≤ p n i j)
    (hpsum : ∀ n, n < H → ∀ i, w n i ≠ 0 → ∑ j, p n i j = 1)
    (hwstep : ∀ n, n < H → ∀ j, w (n + 1) j = ∑ i, w n i * p n i j)
    (hxstep : ∀ n, n < H → ∀ i, w n i ≠ 0 →
      x n i = ∑ j, p n i j • x (n + 1) j)
    (ht : t ≤ H) :
    meanDeviation (w t) (x t) c ≤ meanDeviation (w H) (x H) c := by
  apply prefix_le_terminal (ht := ht)
  intro n hn
  exact finite_barycentric_step (hw n hn) (hp n hn) (hpsum n hn)
    (hwstep n hn) (hxstep n hn)

/-- Even if a prefix is chosen separately for each schedule, averaging its error
uses only the terminal bound, without a sum over possible times. -/
theorem weighted_schedule_prefix_bound
    {σ : Type*} [Fintype σ] {μ D : σ → ℝ} {e : σ → ℕ → ℝ}
    {t : σ → ℕ} {H : ℕ} {K : ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (ht : ∀ s, t s ≤ H)
    (hprefix : ∀ s n, n ≤ H → e s n ≤ K * D s) :
    ∑ s, μ s * e s (t s) ≤ K * (∑ s, μ s * D s) := by
  calc
    ∑ s, μ s * e s (t s) ≤ ∑ s, μ s * (K * D s) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (hprefix s (t s) (ht s)) (hμ s)
    _ = K * (∑ s, μ s * D s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact mul_left_comm _ _ _

end Research.PrefixControl
