import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Exact convergence-window arithmetic from the monitored-circuit manuscript,
scientific_source/modules/06_constants_von_neumann.tex.

The parameters are defined here, rather than assumed to satisfy their target
bounds.  The proof covers every real q ≥ 256, hence the integer local dimensions
in the manuscript.  It does not prove the geometric/decoupling estimates that
use these constants.
-/

namespace Research.Constants

noncomputable def gamma (q : ℝ) : ℝ := 1 / Real.sqrt (1 - 1 / q ^ 4)

noncomputable def tau (q p : ℝ) : ℝ :=
  2 * p + (1 - 2 * p) * (1 / Real.sqrt q)

noncomputable def theta (q p : ℝ) : ℝ := 8 * gamma q ^ 3 * tau q p

noncomputable def K (q p : ℝ) : ℝ :=
  16 * gamma q ^ 4 / (1 - theta q p)

noncomputable def B (q p : ℝ) : ℝ := 2 + K q p / 2

theorem inv_sqrt_le {q : ℝ} (hq : 256 ≤ q) :
    1 / Real.sqrt q ≤ 1 / 16 := by
  have hq0 : 0 ≤ q := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hsq := Real.sq_sqrt hq0
  have hs : (16 : ℝ) ≤ Real.sqrt q := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hs

theorem tau_nonneg {q p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 64) :
    0 ≤ tau q p := by
  have hf : 0 ≤ 1 - 2 * p := by linarith
  exact add_nonneg (by positivity)
    (mul_nonneg hf (one_div_nonneg.mpr (Real.sqrt_nonneg q)))

theorem tau_le {q p : ℝ} (hq : 256 ≤ q) (hp' : p ≤ 1 / 64) :
    tau q p ≤ 47 / 512 := by
  have hf : 0 ≤ 1 - 2 * p := by linarith
  have hi := inv_sqrt_le hq
  have hm := mul_le_mul_of_nonneg_left hi hf
  dsimp [tau]
  nlinarith

theorem gamma_pos_and_le {q : ℝ} (hq : 256 ≤ q) :
    0 < gamma q ∧ gamma q ≤ 257 / 256 := by
  have hq4 : (256 : ℝ) ^ 4 ≤ q ^ 4 := by gcongr
  have hi : 1 / q ^ 4 ≤ 1 / (256 : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (by norm_num) hq4
  have ht : (256 / 257 : ℝ) ^ 2 ≤ 1 - 1 / q ^ 4 := by
    nlinarith
  have ht0 : 0 ≤ 1 - 1 / q ^ 4 := by linarith
  have hsq := Real.sq_sqrt ht0
  have hs0 := Real.sqrt_nonneg (1 - 1 / q ^ 4)
  have hs : (256 / 257 : ℝ) ≤ Real.sqrt (1 - 1 / q ^ 4) := by
    nlinarith
  have hpos : 0 < Real.sqrt (1 - 1 / q ^ 4) := by linarith
  constructor
  · exact one_div_pos.mpr hpos
  · have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 256 / 257) hs
    norm_num [gamma] at h ⊢
    exact h

theorem gamma_four_lt {q : ℝ} (hq : 256 ≤ q) : gamma q ^ 4 < 2 := by
  obtain ⟨hg0, hg⟩ := gamma_pos_and_le hq
  calc
    gamma q ^ 4 ≤ (257 / 256 : ℝ) ^ 4 := by gcongr
    _ < 2 := by norm_num

theorem theta_nonneg_and_lt {q p : ℝ} (hq : 256 ≤ q)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 64) :
    0 ≤ theta q p ∧ theta q p < 3 / 4 := by
  obtain ⟨hg0, hg⟩ := gamma_pos_and_le hq
  have ht0 := tau_nonneg (q := q) hp hp'
  have ht := tau_le hq hp'
  constructor
  · dsimp [theta]
    positivity
  · calc
      theta q p ≤ 8 * (257 / 256 : ℝ) ^ 3 * (47 / 512) := by
        unfold theta
        gcongr
      _ < 3 / 4 := by norm_num

theorem convergence_window {q p : ℝ} (hq : 256 ≤ q)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 64) :
    0 ≤ theta q p ∧ theta q p < 3 / 4 ∧ K q p < 128 ∧ B q p < 66 := by
  obtain ⟨ht0, ht⟩ := theta_nonneg_and_lt hq hp hp'
  have hg4 := gamma_four_lt hq
  have hden : 0 < 1 - theta q p := by linarith
  have hk : K q p < 128 := by
    unfold K
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  refine ⟨ht0, ht, hk, ?_⟩
  unfold B
  linarith

/-- The finite-size arithmetic after the entropy/compression estimate has
already been obtained.  This does not assume or prove an entropy identity. -/
theorem final_entropy_coefficient {L s : ℝ} (hL : 128 ≤ L) (hs : 0 ≤ s) :
    s / 64 * L ≤ (L / 32 - 3 / 2) * s := by
  have hprod : 0 ≤ (L - 96) * s := mul_nonneg (by linarith) hs
  nlinarith

end Research.Constants
