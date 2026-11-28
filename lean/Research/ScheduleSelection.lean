import Research.PrefixControl
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A finite prefix maximum, continuous schedule averages, and one fixed encoder

The maximum is taken before integrating schedules. Product-measure
integrability supplies valid fibers, and the first-moment method selects one
encoder from the terminal error alone. No concrete Haar family or quantum
error functional is assumed to have been constructed by this file.
-/

namespace Research.ScheduleSelection

open MeasureTheory Filter Set

/-- The actual maximum over integer times from zero through the horizon. -/
noncomputable def prefixMax : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => max (prefixMax n f) (f (n + 1))

theorem prefixMax_le_iff {H : ℕ} {f : ℕ → ℝ} {b : ℝ} :
    prefixMax H f ≤ b ↔ ∀ t, t ≤ H → f t ≤ b := by
  induction H with
  | zero => simp [prefixMax]
  | succ n ih =>
      rw [prefixMax, max_le_iff, ih]
      constructor
      · rintro ⟨hbefore, hlast⟩ t ht
        rcases Nat.lt_or_eq_of_le ht with hlt | heq
        · exact hbefore t (Nat.le_of_lt_succ hlt)
        · simpa only [heq] using hlast
      · intro h
        exact ⟨fun t ht => h t (Nat.le_trans ht (Nat.le_succ n)), h _ le_rfl⟩

theorem le_prefixMax {H t : ℕ} {f : ℕ → ℝ} (ht : t ≤ H) :
    f t ≤ prefixMax H f :=
  prefixMax_le_iff.mp le_rfl t ht

/-- The finite maximum really is attained at one of the included times. -/
theorem prefixMax_attained (H : ℕ) (f : ℕ → ℝ) :
    ∃ t, t ≤ H ∧ f t = prefixMax H f := by
  induction H with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      rcases le_total (prefixMax n f) (f (n + 1)) with h | h
      · exact ⟨n + 1, le_rfl, (max_eq_right h).symm⟩
      · obtain ⟨t, ht, hvalue⟩ := ih
        exact ⟨t, Nat.le_trans ht (Nat.le_succ n),
          hvalue.trans (max_eq_left h).symm⟩

/-- Integrability of finitely many errors implies integrability of their maximum. -/
theorem integrable_prefixMax
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℕ → ℝ} {H : ℕ}
    (hf : ∀ t, t ≤ H → Integrable (fun x => f x t) μ) :
    Integrable (fun x => prefixMax H (f x)) μ := by
  induction H with
  | zero => simpa only [prefixMax] using hf 0 le_rfl
  | succ n ih =>
      have hbefore := ih (fun t ht => hf t (Nat.le_trans ht (Nat.le_succ n)))
      exact hbefore.sup (hf (n + 1) le_rfl)

/-- A common pointwise terminal bound controls the integral of the actual
prefix maximum, for arbitrary schedule measures with the stated integrability. -/
theorem integral_prefixMax_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℕ → ℝ} {D : X → ℝ} {H : ℕ} {K ε : ℝ}
    (hK : 0 ≤ K) (hf : ∀ t, t ≤ H → Integrable (fun x => f x t) μ)
    (hD : Integrable D μ) (hbudget : (∫ x, D x ∂μ) ≤ ε)
    (hpoint : ∀ x t, t ≤ H → f x t ≤ K * D x) :
    (∫ x, prefixMax H (f x) ∂μ) ≤ K * ε := by
  calc
    (∫ x, prefixMax H (f x) ∂μ) ≤ ∫ x, K * D x ∂μ :=
      integral_mono (integrable_prefixMax hf) (hD.const_mul K)
        (fun x => prefixMax_le_iff.mpr (hpoint x))
    _ = K * (∫ x, D x ∂μ) := integral_const_mul K D
    _ ≤ K * ε := mul_le_mul_of_nonneg_left hbudget hK

/-- Connect finite-step monotonicity of the record-averaged deviation to the
schedule integral of the maximum recovery error. -/
theorem integral_prefixMax_le_of_steps
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f e : X → ℕ → ℝ} {H : ℕ} {K ε : ℝ}
    (hK : 0 ≤ K) (hf : ∀ t, t ≤ H → Integrable (fun x => f x t) μ)
    (hterminal : Integrable (fun x => e x H) μ)
    (hbudget : (∫ x, e x H ∂μ) ≤ ε)
    (hstep : ∀ x n, n < H → e x n ≤ e x (n + 1))
    (herror : ∀ x t, t ≤ H → f x t ≤ K * e x t) :
    (∫ x, prefixMax H (f x) ∂μ) ≤ K * ε := by
  apply integral_prefixMax_le hK hf hterminal hbudget
  intro x t ht
  exact (herror x t ht).trans (mul_le_mul_of_nonneg_left
    (Research.PrefixControl.prefix_le_terminal (hstep x) ht) hK)

/-- Choose one encoder before the schedule. The same encoder controls every
error in a finite family, each with its own nonnegative conversion constant.
The maximum over all prefixes is inside the schedule integral.

Product integrability is used to avoid selecting an exceptional encoder whose
schedule fibers are nonintegrable. The terminal budget is an integral over
the independent encoder/schedule product distribution. -/
theorem exists_single_encoder_for_prefix_family
    {V X ι : Type*} [MeasurableSpace V] [MeasurableSpace X] [Fintype ι]
    {ν : Measure V} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {D : V → X → ℝ} {f : ι → V → X → ℕ → ℝ}
    {K : ι → ℝ} {H : ℕ} {ε : ℝ}
    (hK : ∀ i, 0 ≤ K i)
    (hD : Integrable (fun z : V × X => D z.1 z.2) (ν.prod μ))
    (hf : ∀ i t, t ≤ H →
      Integrable (fun z : V × X => f i z.1 z.2 t) (ν.prod μ))
    (hbudget : (∫ z : V × X, D z.1 z.2 ∂ν.prod μ) ≤ ε)
    (hpoint : ∀ i v x t, t ≤ H → f i v x t ≤ K i * D v x) :
    ∃ v : V,
      Integrable (D v) μ ∧ (∫ x, D v x ∂μ) ≤ ε ∧
      ∀ i, Integrable (fun x => prefixMax H (f i v x)) μ ∧
        (∫ x, prefixMax H (f i v x) ∂μ) ≤ K i * ε := by
  have hmax : ∀ i, Integrable
      (fun z : V × X => prefixMax H (f i z.1 z.2)) (ν.prod μ) :=
    fun i => integrable_prefixMax (hf i)
  have hgood : ∀ᵐ v ∂ν,
      Integrable (D v) μ ∧ ∀ i, Integrable (fun x => prefixMax H (f i v x)) μ := by
    exact hD.prod_right_ae.and (ae_all_iff.mpr (fun i => (hmax i).prod_right_ae))
  obtain ⟨v, hv, hmean⟩ := exists_notMem_null_le_integral
    hD.integral_prod_left (ae_iff.mp hgood)
  have hvGood : Integrable (D v) μ ∧
      ∀ i, Integrable (fun x => prefixMax H (f i v x)) μ := by
    simpa only [mem_setOf_eq, not_not] using hv
  have hvBudget : (∫ x, D v x ∂μ) ≤ ε := by
    apply hmean.trans
    simpa only [integral_prod _ hD] using hbudget
  refine ⟨v, hvGood.1, hvBudget, ?_⟩
  intro i
  refine ⟨hvGood.2 i, ?_⟩
  calc
    (∫ x, prefixMax H (f i v x) ∂μ) ≤ ∫ x, K i * D v x ∂μ :=
      integral_mono (hvGood.2 i) (hvGood.1.const_mul (K i))
        (fun x => prefixMax_le_iff.mpr (hpoint i v x))
    _ = K i * (∫ x, D v x ∂μ) := integral_const_mul _ _
    _ ≤ K i * ε := mul_le_mul_of_nonneg_left hvBudget (hK i)

end Research.ScheduleSelection
