import Research.TemporalCore
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Exact independent-mask pushforward through disjoint physical intervals

An elementary opportunity belongs to one actual outgoing wire. Regrouping
the elementary bits by the fibers of that ownership function is an explicit
bijection. Summing their Bernoulli product mass proves the full effective
mask law; neither effective independence nor a marginal law is assumed.
-/

namespace Research.MaskPushforward

open scoped BigOperators
open Research.TemporalCore

variable {O E : Type*} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

abbrev Fiber (f : O → E) (e : E) := {o : O // f o = e}

def regroup (f : O → E) : (O → Bool) ≃ ((e : E) → Fiber f e → Bool) where
  toFun σ e o := σ o.val
  invFun ρ o := ρ (f o) ⟨o, rfl⟩
  left_inv _ := rfl
  right_inv ρ := by
    funext e o
    rcases o with ⟨o, ho⟩
    subst e
    rfl

noncomputable def anyMeasured {I : Type*} [Fintype I] (σ : I → Bool) : Bool :=
  by classical exact decide (∃ i, σ i = true)

theorem anyMeasured_false_iff {I : Type*} [Fintype I] (σ : I → Bool) :
    anyMeasured σ = false ↔ σ = fun _ => false := by
  classical
  simp only [anyMeasured, decide_eq_false_iff_not, not_exists]
  constructor
  · intro h
    funext i
    cases hi : σ i
    · rfl
    · exact False.elim (h i hi)
  · intro h i
    rw [h]
    simp

theorem false_record_mass {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    (∑ σ : I → Bool, if anyMeasured σ = false then maskMass p σ else 0) =
      ∏ i, (1 - p i) := by
  classical
  simp only [anyMeasured_false_iff]
  simp [maskMass]

/-- Exact OR distribution, also for empty fibers. This is an algebraic
identity for arbitrary real parameters; probability conditions are used
only when interpreting the nonnegative product masses. -/
theorem anyMeasured_mass {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (b : Bool) :
    (∑ σ : I → Bool, if anyMeasured σ = b then maskMass p σ else 0) =
      if b then 1 - ∏ i, (1 - p i) else ∏ i, (1 - p i) := by
  classical
  cases b
  · exact false_record_mass p
  · have hsplit :
        (∑ σ : I → Bool, if anyMeasured σ = false then maskMass p σ else 0) +
        (∑ σ : I → Bool, if anyMeasured σ = true then maskMass p σ else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      convert maskMass_sum_one p using 1
      apply Finset.sum_congr rfl
      intro σ _
      cases anyMeasured σ <;> simp
    rw [false_record_mass p] at hsplit
    simp only [if_true]
    linarith

noncomputable def effective (f : O → E) (σ : O → Bool) (e : E) : Bool :=
  anyMeasured (fun o : Fiber f e => σ o.val)

def effectiveParameter (f : O → E) (p : O → ℝ) (e : E) : ℝ :=
  1 - ∏ o : Fiber f e, (1 - p o.val)

omit [DecidableEq O] in
theorem regroup_mass (f : O → E) (p : O → ℝ) (σ : O → Bool) :
    (∏ e, maskMass (fun o : Fiber f e => p o.val) (regroup f σ e)) =
      maskMass p σ := by
  simp only [maskMass, regroup, Equiv.coe_fn_mk]
  calc
    _ = ∏ x : (e : E) × Fiber f e, (if σ x.2.val then p x.2.val else 1 - p x.2.val) :=
      (Fintype.prod_sigma _).symm
    _ = _ := (Equiv.sigmaFiberEquiv f).prod_comp (fun o => if σ o then p o else 1 - p o)

omit [DecidableEq E] in
theorem joint_indicator_product {A : E → Type*} [∀ e, Fintype (A e)]
    (w : (e : E) → A e → ℝ) (g : (e : E) → A e → Bool)
    (ρ : (e : E) → A e) (η : E → Bool) :
    (if (fun e => g e (ρ e)) = η then ∏ e, w e (ρ e) else 0) =
      ∏ e, if g e (ρ e) = η e then w e (ρ e) else 0 := by
  classical
  by_cases h : (fun e => g e (ρ e)) = η
  · have he (e) : g e (ρ e) = η e := congrFun h e
    rw [if_pos h]
    simp only [he, if_true]
  · rw [if_neg h]
    symm
    obtain ⟨e, he⟩ : ∃ e, g e (ρ e) ≠ η e := by
      by_contra hn
      apply h
      funext e
      exact Classical.byContradiction (fun he => hn ⟨e, he⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

/-- The entire effective mask has the product law with the derived OR
probabilities. This proves independence of all effective edges at once. -/
theorem effective_mask_mass (f : O → E) (p : O → ℝ) (η : E → Bool) :
    (∑ σ : O → Bool, if effective f σ = η then maskMass p σ else 0) =
      maskMass (effectiveParameter f p) η := by
  classical
  rw [← (regroup f).symm.sum_comp]
  have hr (ρ : (e : E) → Fiber f e → Bool) :
      maskMass p ((regroup f).symm ρ) =
        ∏ e, maskMass (fun o : Fiber f e => p o.val) (ρ e) := by
    simpa only [Equiv.apply_symm_apply] using
      (regroup_mass f p ((regroup f).symm ρ)).symm
  have he (ρ : (e : E) → Fiber f e → Bool) :
      effective f ((regroup f).symm ρ) = fun e => anyMeasured (ρ e) := by
    funext e
    unfold effective
    congr 1
    funext o
    change ρ (f o.val) ⟨o.val, rfl⟩ = ρ e o
    rcases o with ⟨o, ho⟩
    subst e
    rfl
  simp_rw [hr, he, joint_indicator_product]
  rw [← Fintype.prod_sum (fun e (x : Fiber f e → Bool) =>
    if anyMeasured x = η e then maskMass (fun o : Fiber f e => p o.val) x else 0)]
  simp_rw [anyMeasured_mass]
  unfold maskMass effectiveParameter
  apply Finset.prod_congr rfl
  intro e _
  cases η e <;> simp

/-- Every observable of the effective mask has exactly the pushforward
expectation. In particular this transports the proved contour average
from the effective-edge product law to the elementary measurement law. -/
theorem effective_expectation (f : O → E) (p : O → ℝ) (F : (E → Bool) → ℝ) :
    (∑ σ : O → Bool, maskMass p σ * F (effective f σ)) =
      ∑ η : E → Bool, maskMass (effectiveParameter f p) η * F η := by
  classical
  calc
    _ = ∑ σ : O → Bool, ∑ η : E → Bool,
        if effective f σ = η then maskMass p σ * F η else 0 := by simp
    _ = ∑ η : E → Bool,
        (∑ σ : O → Bool, if effective f σ = η then maskMass p σ else 0) * F η := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro η _
      simp only [Finset.sum_mul, ite_mul, zero_mul]
    _ = _ := by simp_rw [effective_mask_mass]

end Research.MaskPushforward
