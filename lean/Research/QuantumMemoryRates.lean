import Research.QuantumTemporalBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# Explicit exponential memory and purification constants

All rates use the manuscript's actual integer number of logical qubits.
The floor, dimension constraint, exponential remainder and final powers of
two are established here from the proved convergence window.
-/

namespace Research.QuantumMemoryRates

open Research.Constants

def horizon (L : ℕ) : ℕ := 2 ^ (L / 32)

noncomputable def epsilon (L : ℕ) : ℝ := 512 * (2 : ℝ) ^ (-(13 : ℝ) * L / 64)

noncomputable def diamondRate (L : ℕ) : ℝ := 512 * (2 : ℝ) ^ (-(11 : ℝ) * L / 64)

noncomputable def purificationRate (L : ℕ) : ℝ := 3 * (2 : ℝ) ^ (-(L : ℝ) / 64)

theorem horizon_pos (L : ℕ) : 0 < horizon L := pow_pos (by norm_num) _

theorem horizon_ge_sixteen {L : ℕ} (hL : 128 ≤ L) : 16 ≤ horizon L := by
  have hk : 4 ≤ L / 32 := by omega
  exact pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hk

theorem horizon_le_physical_dimension (L : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    horizon L ≤ q ^ L := by
  exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (Nat.div_le_self L 32)).trans
    (pow_le_pow_left₀ (by omega : 0 ≤ (2 : ℕ)) hq L)

private theorem qubit_floor_bounds (L : ℕ) :
    (L / 32 : ℕ) ≤ (L : ℝ) / 32 ∧ (L : ℝ) / 32 - 1 ≤ (L / 32 : ℕ) := by
  have h₁ : (L / 32) * 32 ≤ L := by omega
  have h₂ : L < (L / 32 + 1) * 32 := by omega
  have h₁R : (L / 32 : ℕ) * (32 : ℝ) ≤ L := by exact_mod_cast h₁
  have h₂R : (L : ℝ) < ((L / 32 : ℕ) + 1) * (32 : ℝ) := by exact_mod_cast h₂
  constructor <;> linarith

theorem horizon_le_rpow (L : ℕ) : (horizon L : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 32) := by
  rw [horizon, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (qubit_floor_bounds L).1

theorem inverse_horizon_bound (L : ℕ) :
    (horizon L : ℝ)⁻¹ ≤ 2 * (2 : ℝ) ^ (-(L : ℝ) / 32) := by
  calc
    (horizon L : ℝ)⁻¹ = (2 : ℝ) ^ (-(L / 32 : ℕ) : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      simp only [horizon, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ (1 - (L : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have h := (qubit_floor_bounds L).2
        linarith)
    _ = 2 * (2 : ℝ) ^ (-(L : ℝ) / 32) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one, neg_div]

theorem sqrt_dimension_bound (L : ℕ) {d : ℕ} (hd : d ≤ horizon L) :
    Real.sqrt d ≤ (2 : ℝ) ^ ((L : ℝ) / 64) := by
  have hdR : (d : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 32) :=
    (Nat.cast_le.mpr hd).trans (horizon_le_rpow L)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Real.rpow_nonneg (by norm_num) _, ?_⟩
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  convert hdR using 1
  congr 1
  ring

theorem theta_power_binary_bound {q p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (L : ℕ) :
    theta q p ^ L ≤ (2 : ℝ) ^ (-(L : ℝ) / 4) := by
  have hθ := theta_nonneg_and_lt hq hp0 hp1
  have hr : (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 : ℝ)⁻¹ :=
    (Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  have he : (1 / 2 : ℝ) ^ (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
  rw [he] at hr
  calc
    theta q p ^ L ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ L :=
      pow_le_pow_left₀ hθ.1 (hθ.2.le.trans hr) L
    _ = (2 : ℝ) ^ (-(L : ℝ) / 4) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

theorem K_nonneg {q p : ℝ} (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    0 ≤ K q p := by
  have hθ := (theta_nonneg_and_lt hq hp0 hp1).2
  exact div_nonneg (by positivity) (by linarith)

theorem exponent_budget_bound {q p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (L : ℕ) {T : ℕ} (hT : T ≤ horizon L) :
    K q p * (T + 1 : ℝ) * theta q p ^ L ≤
      256 * (2 : ℝ) ^ (-(7 : ℝ) * L / 32) := by
  have hθ := theta_nonneg_and_lt hq hp0 hp1
  have hk := (convergence_window hq hp0 hp1).2.2.1.le
  have hH : (1 : ℝ) ≤ horizon L := by exact_mod_cast horizon_pos L
  have hTR : (T : ℝ) ≤ horizon L := Nat.cast_le.mpr hT
  have ht : (T + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ ((L : ℝ) / 32) := by
    have hh := horizon_le_rpow L
    linarith
  calc
    K q p * (T + 1 : ℝ) * theta q p ^ L ≤
        128 * (2 * (2 : ℝ) ^ ((L : ℝ) / 32)) * (2 : ℝ) ^ (-(L : ℝ) / 4) :=
      mul_le_mul (mul_le_mul hk ht (by positivity) (by norm_num))
        (theta_power_binary_bound hq hp0 hp1 L) (pow_nonneg hθ.1 _) (by positivity)
    _ = 256 * ((2 : ℝ) ^ ((L : ℝ) / 32) * (2 : ℝ) ^ (-(L : ℝ) / 4)) := by ring
    _ = 256 * (2 : ℝ) ^ (-(7 : ℝ) * L / 32) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring

theorem exponent_budget_lt_one {q p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) {L T : ℕ} (hL : 128 ≤ L)
    (hT : T ≤ horizon L) : K q p * (T + 1 : ℝ) * theta q p ^ L < 1 := by
  have hLR : (128 : ℝ) ≤ L := by exact_mod_cast hL
  calc
    K q p * (T + 1 : ℝ) * theta q p ^ L ≤
        256 * (2 : ℝ) ^ (-(7 : ℝ) * L / 32) := exponent_budget_bound hq hp0 hp1 L hT
    _ ≤ 256 * (2 : ℝ) ^ (-9 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
    _ < 1 := by norm_num

/-- The actual global temporal graph bound has the stated small-error
rate at the exponentially long, integer-valued storage horizon. -/
theorem temporal_horizon_bound {q p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) {L d T : ℕ} (hL : 128 ≤ L)
    (hd : d ≤ horizon L) (hT : T ≤ horizon L) :
    Real.sqrt d * (Real.exp (K q p * (T + 1 : ℝ) * theta q p ^ L) - 1) ≤ epsilon L := by
  let z := K q p * (T + 1 : ℝ) * theta q p ^ L
  have hz0 : 0 ≤ z := mul_nonneg
    (mul_nonneg (K_nonneg hq hp0 hp1) (by positivity))
    (pow_nonneg (theta_nonneg_and_lt hq hp0 hp1).1 _)
  have hz1 : z ≤ 1 := (exponent_budget_lt_one hq hp0 hp1 hL hT).le
  have hexp : Real.exp z - 1 ≤ 2 * z := by
    have h := Real.abs_exp_sub_one_le (show |z| ≤ 1 by simpa only [abs_of_nonneg hz0] using hz1)
    rw [abs_of_nonneg hz0] at h
    exact (le_abs_self _).trans h
  have herror : Real.exp z - 1 ≤ 512 * (2 : ℝ) ^ (-(7 : ℝ) * L / 32) := by
    have hz := exponent_budget_bound hq hp0 hp1 L hT
    dsimp [z] at hexp
    linarith
  have he0 : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hz0)
  calc
    Real.sqrt d * (Real.exp z - 1) ≤
        (2 : ℝ) ^ ((L : ℝ) / 64) * (512 * (2 : ℝ) ^ (-(7 : ℝ) * L / 32)) :=
      mul_le_mul (sqrt_dimension_bound L hd) herror he0 (by positivity)
    _ = 512 * ((2 : ℝ) ^ ((L : ℝ) / 64) * (2 : ℝ) ^ (-(7 : ℝ) * L / 32)) := by ring
    _ = epsilon L := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), epsilon]
      congr 2
      ring

theorem dimension_times_epsilon (L : ℕ) {d : ℕ} (hd : d ≤ horizon L) :
    (d : ℝ) * epsilon L ≤ diamondRate L := by
  have hdR : (d : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 32) :=
    (Nat.cast_le.mpr hd).trans (horizon_le_rpow L)
  calc
    (d : ℝ) * epsilon L ≤ (2 : ℝ) ^ ((L : ℝ) / 32) * epsilon L :=
      mul_le_mul_of_nonneg_right hdR (by unfold epsilon; positivity)
    _ = 512 * ((2 : ℝ) ^ ((L : ℝ) / 32) * (2 : ℝ) ^ (-(13 : ℝ) * L / 64)) := by
      unfold epsilon
      ring
    _ = diamondRate L := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), diamondRate]
      congr 2
      ring

theorem purification_terminal_rate {L : ℕ} (hL : 128 ≤ L) :
    (horizon L : ℝ)⁻¹ + epsilon L / 2 ≤ 3 * (2 : ℝ) ^ (-(L : ℝ) / 32) := by
  have hLR : (128 : ℝ) ≤ L := by exact_mod_cast hL
  have he : epsilon L / 2 ≤ (2 : ℝ) ^ (-(L : ℝ) / 32) := by
    calc
      epsilon L / 2 = (2 : ℝ) ^ (8 + (-(13 : ℝ) * L / 64)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num [epsilon]
        ring
      _ ≤ (2 : ℝ) ^ (-(L : ℝ) / 32) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hi := inverse_horizon_bound L
  linarith

theorem purification_threshold_rate (L : ℕ) :
    (3 * (2 : ℝ) ^ (-(L : ℝ) / 32)) / (2 : ℝ) ^ (-(L : ℝ) / 64) =
      purificationRate L := by
  rw [mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), purificationRate]
  congr 2
  ring

end Research.QuantumMemoryRates
