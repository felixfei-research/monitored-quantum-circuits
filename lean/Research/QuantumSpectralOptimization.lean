import Research.QuantumMemoryRates
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Admissible integer compression for the actual spectral bound

The compression dimension is constructed by a natural floor. Its dimension
constraint follows from the concrete q, theta parameters, and its two error
terms give the precise manuscript coefficient B = 2 + K/2.
-/

namespace Research.QuantumSpectralOptimization

open Research.Constants Research.QuantumMemoryRates

private theorem floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hd : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have h := Nat.lt_floor_add_one x
  linarith

private theorem cube_root_eq {y : ℝ} (hy : 0 ≤ y) :
    (y ^ (1 / (3 : ℝ))) ^ 3 = y := by
  simpa only [one_div] using Real.rpow_inv_natCast_pow hy (by norm_num : (3 : ℕ) ≠ 0)

theorem integer_compression_choice {a R : ℕ} (hR : 1 ≤ R) (hRa : R ≤ a)
    {t C : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hat : 1 ≤ (a : ℝ) * t ^ 2)
    (hC : 0 ≤ C) :
    ∃ d : ℕ, 0 < d ∧ d ≤ a ∧
      (R : ℝ) / d + (C / 2) * Real.sqrt d * t ≤
        (2 + C / 2) * ((R : ℝ) * t ^ 2) ^ (1 / (3 : ℝ)) := by
  let c := ((R : ℝ) * t ^ 2) ^ (1 / (3 : ℝ))
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hRaR : (R : ℝ) ≤ a := Nat.cast_le.mpr hRa
  have hc0 : 0 < c := Real.rpow_pos_of_pos (mul_pos hR0 (pow_pos ht0 _)) _
  have hc3 : c ^ 3 = (R : ℝ) * t ^ 2 := cube_root_eq (by positivity)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
  have hcR : c ≤ R := by
    apply (pow_le_pow_iff_left₀ hc0.le hR0.le (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [hc3]
    calc
      (R : ℝ) * t ^ 2 ≤ R * 1 := mul_le_mul_of_nonneg_left ht2 hR0.le
      _ ≤ R * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hR2 hR0.le
      _ = (R : ℝ) ^ 3 := by ring
  let x := (R : ℝ) / c
  have hx1 : 1 ≤ x := (one_le_div hc0).mpr hcR
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxc : x * c = R := div_mul_cancel₀ _ hc0.ne'
  have hxa : x ≤ a := by
    apply (div_le_iff₀ hc0).mpr
    apply (pow_le_pow_iff_left₀ hR0.le (mul_nonneg ha0 hc0.le)
      (by norm_num : (3 : ℕ) ≠ 0)).mp
    have hsq : (R : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 * t ^ 2 := by
      calc
        (R : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hRaR _
        _ ≤ (a : ℝ) ^ 2 * ((a : ℝ) * t ^ 2) :=
          le_mul_of_one_le_right (sq_nonneg _) hat
        _ = (a : ℝ) ^ 3 * t ^ 2 := by ring
    calc
      (R : ℝ) ^ 3 = (R : ℝ) * (R : ℝ) ^ 2 := by ring
      _ ≤ (R : ℝ) * ((a : ℝ) ^ 3 * t ^ 2) := mul_le_mul_of_nonneg_left hsq hR0.le
      _ = ((a : ℝ) * c) ^ 3 := by rw [mul_pow, hc3]; ring
  have hxt : x * t ^ 2 = c ^ 2 := by
    apply (mul_right_cancel₀ hc0.ne')
    calc
      (x * t ^ 2) * c = (x * c) * t ^ 2 := by ring
      _ = (R : ℝ) * t ^ 2 := by rw [hxc]
      _ = c ^ 2 * c := by rw [← hc3]; ring
  have hroot : Real.sqrt x * t = c := by
    have hs := Real.sq_sqrt hx0.le
    have hnon := mul_nonneg (Real.sqrt_nonneg x) ht0.le
    have hsquare : (Real.sqrt x * t) ^ 2 = c ^ 2 := by
      rw [mul_pow, hs, hxt]
    nlinarith
  let d := ⌊x⌋₊
  have hd0 : 0 < d := Nat.floor_pos.mpr hx1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hdx : (d : ℝ) ≤ x := Nat.floor_le hx0.le
  have hdhalf : x / 2 ≤ (d : ℝ) := floor_ge_half hx1
  have hfirst : (R : ℝ) / d ≤ 2 * c := by
    apply (div_le_iff₀ hdR).mpr
    have h := mul_le_mul_of_nonneg_right (show x ≤ 2 * (d : ℝ) by linarith) hc0.le
    rw [hxc] at h
    nlinarith
  have hsecond : Real.sqrt d * t ≤ c := by
    rw [← hroot]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdx) ht0.le
  refine ⟨d, hd0, Nat.floor_le_of_le hxa, ?_⟩
  have hweighted := mul_le_mul_of_nonneg_left hsecond
    (show 0 ≤ C / 2 from div_nonneg hC (by norm_num))
  dsimp only [c] at hfirst hweighted
  nlinarith

theorem theta_lower_and_capacity {q p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) :
    0 < theta q p ∧ 1 / Real.sqrt q ≤ theta q p ∧ 1 ≤ q * theta q p ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hv0 : 0 < 1 / Real.sqrt q := one_div_pos.mpr hs0
  have hv1 : 1 / Real.sqrt q ≤ 1 := (inv_sqrt_le hq).trans (by norm_num)
  have ht : 1 / Real.sqrt q ≤ tau q p := by
    have h := mul_nonneg hp0 (sub_nonneg.mpr hv1)
    unfold tau
    nlinarith
  have hg := Research.QuantumTemporalBudget.gamma_ge_one hq
  have hg3 : 1 ≤ gamma q ^ 3 := one_le_pow₀ hg
  have hτ0 : 0 ≤ tau q p := (tau_nonneg hp0 hp1)
  have htθ : tau q p ≤ theta q p := by
    unfold theta
    exact le_mul_of_one_le_left hτ0 (by linarith)
  have hl := ht.trans htθ
  have hunit : q * (1 / Real.sqrt q) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hq0.le]
    field_simp
  refine ⟨hv0.trans_le hl, hl, ?_⟩
  rw [← hunit]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0.le hl 2) hq0.le

/-- The concrete q, p window supplies every admissibility condition of the
integer optimizer, so this choice contains no geometric or quantum premise. -/
theorem manuscript_compression_choice {q : ℕ} {p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (n : ℕ) {R : ℕ}
    (hR : 1 ≤ R) (hRq : R ≤ q ^ n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ q ^ n ∧
      (R : ℝ) / d + (K q p / 2) * Real.sqrt d * theta q p ^ n ≤
        B q p * ((R : ℝ) * theta q p ^ (2 * n)) ^ (1 / (3 : ℝ)) := by
  have hqR : (256 : ℝ) ≤ q := by exact_mod_cast hq
  have hθ := theta_nonneg_and_lt hqR hp0 hp1
  have hl := theta_lower_and_capacity hqR hp0 hp1
  have ht0 : 0 < theta q p ^ n := pow_pos hl.1 _
  have ht1 : theta q p ^ n ≤ 1 := pow_le_one₀ hθ.1 (by linarith)
  have hcap : 1 ≤ ((q ^ n : ℕ) : ℝ) * (theta q p ^ n) ^ 2 := by
    rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow]
    exact one_le_pow₀ hl.2.2
  have h := integer_compression_choice hR hRq ht0 ht1 hcap (K_nonneg hqR hp0 hp1)
  have he : theta q p ^ (2 * n) = (theta q p ^ n) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  simpa only [B, he] using h

theorem numerical_spectral_coefficient {q p : ℝ} (hq : 256 ≤ q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (L R : ℕ) :
    B q p * ((R : ℝ) * theta q p ^ L) ^ (1 / (3 : ℝ)) ≤
      66 * ((R : ℝ) * (3 / 4 : ℝ) ^ L) ^ (1 / (3 : ℝ)) := by
  have hθ := theta_nonneg_and_lt hq hp0 hp1
  have hB := (convergence_window hq hp0 hp1).2.2.2.le
  exact mul_le_mul hB
    (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg R) (pow_nonneg hθ.1 _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.1 hθ.2.le L) (Nat.cast_nonneg R))
      (by norm_num))
    (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg R) (pow_nonneg hθ.1 _)) _)
    (by norm_num)

end Research.QuantumSpectralOptimization
