import Research.HaarChoiCore
import Mathlib.Data.Matrix.Basis

/-!
# Fourth unitary-entry moments from actual left Haar invariance

The moment is an integral over the genuine unitary matrix group. Diagonal
phases, row permutations, an explicit two-coordinate unitary and column
orthogonality determine it. No twirl or moment formula is an input.
-/

namespace Research.HaarFourthMoment

open scoped BigOperators Matrix
open MeasureTheory Research.HaarChoiCore

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def fourthIntegrand (a b c d e f g h : n)
    (U : Matrix.unitaryGroup n ℂ) : ℂ :=
  U a b * U c d * star (U e f) * star (U g h)

noncomputable def phaseMatrix (a : n) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => if i = a then Complex.I else 1)

theorem phaseMatrix_unitary (a : n) : phaseMatrix a ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [phaseMatrix, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a <;> simp [Matrix.diagonal, hi]
  · simp [Matrix.diagonal, hij]

noncomputable def phaseUnitary (a : n) : Matrix.unitaryGroup n ℂ :=
  ⟨phaseMatrix a, phaseMatrix_unitary a⟩

theorem phaseUnitary_mul_entry (a : n) (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    (phaseUnitary a * U) i j = (if i = a then Complex.I else 1) * U i j := by
  change (phaseMatrix a * U.val) i j = _
  exact Matrix.diagonal_mul _ _ _ _

omit [Fintype n] in
theorem exists_permutation_pair (a c i j : n) (hac : a ≠ c) (hij : i ≠ j) :
    ∃ p : n ≃ n, p a = i ∧ p c = j := by
  let p := Equiv.swap a i
  have hpa : p a = i := Equiv.swap_apply_left a i
  have hpc : p c ≠ i := by
    intro h
    exact hac (p.injective (hpa.trans h.symm))
  refine ⟨p.trans (Equiv.swap (p c) j), ?_, ?_⟩
  · simp only [Equiv.trans_apply, hpa]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hpc) hij
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

noncomputable def mixVector (a c : n) : n → ℂ := Pi.single a 1 + Pi.single c 1

omit [Fintype n] in
theorem star_mixVector (a c : n) : star (mixVector a c) = mixVector a c := by
  ext i
  simp [mixVector, Pi.single_apply]

theorem mixVector_dot (a c : n) (hac : a ≠ c) :
    mixVector a c ⬝ᵥ mixVector a c = 2 := by
  norm_num [mixVector, dotProduct_add, hac, Ne.symm hac]

noncomputable def mixProjection (a c : n) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • Matrix.vecMulVec (mixVector a c) (mixVector a c)

omit [Fintype n] in
theorem mixProjection_star (a c : n) :
    (mixProjection a c).conjTranspose = mixProjection a c := by
  simp [mixProjection, Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec,
    star_mixVector]

theorem mixProjection_idempotent (a c : n) (hac : a ≠ c) :
    mixProjection a c * mixProjection a c = mixProjection a c := by
  rw [mixProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    mixVector_dot a c hac]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A two-coordinate mixing unitary with rational complex entries. The
projection construction avoids square-root and trigonometric interfaces. -/
noncomputable def mixMatrix (a c : n) : Matrix n n ℂ :=
  1 + (Complex.I - 1) • mixProjection a c

theorem mixMatrix_unitary (a c : n) (hac : a ≠ c) :
    mixMatrix a c ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change mixMatrix a c * (mixMatrix a c).conjTranspose = 1
  simp only [mixMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, mixProjection_star, star_sub, star_one,
    Complex.star_def, Complex.conj_I, add_mul, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, mixProjection_idempotent a c hac, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(mixProjection a c i j) * Complex.I_mul_I

noncomputable def mixUnitary (a c : n) (hac : a ≠ c) : Matrix.unitaryGroup n ℂ :=
  ⟨mixMatrix a c, mixMatrix_unitary a c hac⟩

theorem mixUnitary_mul_entry (a c : n) (hac : a ≠ c)
    (U : Matrix.unitaryGroup n ℂ) (b : n) :
    (mixUnitary a c hac * U) a b =
      ((1 + Complex.I) / 2) * U a b + ((Complex.I - 1) / 2) * U c b := by
  change (mixMatrix a c * U.val) a b = _
  rw [mixMatrix, add_mul, one_mul, Matrix.smul_mul, mixProjection, Matrix.smul_mul,
    Matrix.vecMulVec_mul]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mixVector, Matrix.add_vecMul, hac]
  ring

section Integrals

variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ))

noncomputable def fourth (a b c d e f g h : n) : ℂ :=
  ∫ U, fourthIntegrand a b c d e f g h U ∂μ

theorem integrable_fourth [IsProbabilityMeasure μ] (a b c d e f g h : n) :
    Integrable (fourthIntegrand a b c d e f g h) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (((((continuous_unitary_entry a b).mul (continuous_unitary_entry c d)).mul
      (continuous_unitary_entry e f).star).mul
      (continuous_unitary_entry g h).star).aestronglyMeasurable)
  filter_upwards [] with U
  simp only [norm_mul, norm_star]
  have ha := entry_norm_bound_of_unitary U.prop a b
  have hc := entry_norm_bound_of_unitary U.prop c d
  have he := entry_norm_bound_of_unitary U.prop e f
  have hg := entry_norm_bound_of_unitary U.prop g h
  calc
    _ ≤ (1 * 1 : ℝ) * 1 * 1 := mul_le_mul
      (mul_le_mul (mul_le_mul ha hc (norm_nonneg _) zero_le_one)
        he (norm_nonneg _) (by positivity)) hg (norm_nonneg _) (by positivity)
    _ = 1 := by norm_num

theorem fourth_unmatched [μ.IsMulLeftInvariant] (a b c d e f g h : n)
    (hp : ¬ ((a = e ∧ c = g) ∨ (a = g ∧ c = e))) :
    fourth μ a b c d e f g h = 0 := by
  unfold fourth
  by_cases hae : a = e
  · subst e
    have hcg : c ≠ g := fun hc => hp (Or.inl ⟨rfl, hc⟩)
    by_cases hag : a = g
    · subst g
      apply integral_eq_zero_of_mul_left_eq_neg (g := signUnitary c)
      intro U
      simp [fourthIntegrand, signUnitary_mul_entry, Ne.symm hcg]
    · apply integral_eq_zero_of_mul_left_eq_neg (g := signUnitary g)
      intro U
      simp [fourthIntegrand, signUnitary_mul_entry, hag, hcg]
  · by_cases hag : a = g
    · subst g
      have hce : c ≠ e := fun hc => hp (Or.inr ⟨rfl, hc⟩)
      apply integral_eq_zero_of_mul_left_eq_neg (g := signUnitary e)
      intro U
      simp [fourthIntegrand, signUnitary_mul_entry, hae, hce]
    · by_cases hac : a = c
      · subst c
        apply integral_eq_zero_of_mul_left_eq_neg (g := phaseUnitary a)
        intro U
        simp only [fourthIntegrand, phaseUnitary_mul_entry, ite_true,
          if_neg (Ne.symm hae), if_neg (Ne.symm hag), one_mul]
        linear_combination (U a b * U a d * star (U e f) * star (U g h)) * Complex.I_mul_I
      · apply integral_eq_zero_of_mul_left_eq_neg (g := signUnitary a)
        intro U
        simp [fourthIntegrand, signUnitary_mul_entry, Ne.symm hac, Ne.symm hae, Ne.symm hag]

theorem fourth_permutation [μ.IsMulLeftInvariant] (p : n ≃ n)
    (a b c d e f g h : n) :
    fourth μ (p a) b (p c) d (p e) f (p g) h = fourth μ a b c d e f g h := by
  have hi := integral_mul_left_eq_self (μ := μ)
    (fourthIntegrand a b c d e f g h) (permutationUnitary p)
  simpa only [fourth, fourthIntegrand, permutationUnitary_mul_entry] using hi

theorem fourth_same_row [μ.IsMulLeftInvariant] (a i b d f h : n) :
    fourth μ a b a d a f a h = fourth μ i b i d i f i h := by
  simpa only [Equiv.swap_apply_left] using
    (fourth_permutation μ (Equiv.swap a i) a b a d a f a h).symm

theorem fourth_direct_rows [μ.IsMulLeftInvariant] (a c i j b d f h : n)
    (hac : a ≠ c) (hij : i ≠ j) :
    fourth μ a b c d a f c h = fourth μ i b j d i f j h := by
  obtain ⟨p, hpa, hpc⟩ := exists_permutation_pair a c i j hac hij
  simpa only [hpa, hpc] using (fourth_permutation μ p a b c d a f c h).symm

theorem fourth_cross_rows [μ.IsMulLeftInvariant] (a c i j b d f h : n)
    (hac : a ≠ c) (hij : i ≠ j) :
    fourth μ a b c d c f a h = fourth μ i b j d j f i h := by
  obtain ⟨p, hpa, hpc⟩ := exists_permutation_pair a c i j hac hij
  simpa only [hpa, hpc] using (fourth_permutation μ p a b c d c f a h).symm

omit [BorelSpace (Matrix.unitaryGroup n ℂ)] in
theorem fourth_swap_first (a b c d e f g h : n) :
    fourth μ a b c d e f g h = fourth μ c d a b e f g h := by
  unfold fourth
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by simp only [fourthIntegrand]; ring

omit [BorelSpace (Matrix.unitaryGroup n ℂ)] in
theorem fourth_swap_last (a b c d e f g h : n) :
    fourth μ a b c d e f g h = fourth μ a b c d g h e f := by
  unfold fourth
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by simp only [fourthIntegrand]; ring

end Integrals

def selectRow (a c : n) (s : Bool) : n := if s then c else a

noncomputable def mixCoefficient (s : Bool) : ℂ :=
  if s then (Complex.I - 1) / 2 else (1 + Complex.I) / 2

abbrev FourBits := Bool × Bool × Bool × Bool

noncomputable def fourthCoefficient (s : FourBits) : ℂ :=
  mixCoefficient s.1 * mixCoefficient s.2.1 *
    star (mixCoefficient s.2.2.1) * star (mixCoefficient s.2.2.2)

theorem mix_fourth_expansion (a c : n) (hac : a ≠ c) (b d f h : n)
    (U : Matrix.unitaryGroup n ℂ) :
    fourthIntegrand a b a d a f a h (mixUnitary a c hac * U) =
      ∑ s : FourBits, fourthCoefficient s * fourthIntegrand
        (selectRow a c s.1) b (selectRow a c s.2.1) d
        (selectRow a c s.2.2.1) f (selectRow a c s.2.2.2) h U := by
  simp only [fourthIntegrand, mixUnitary_mul_entry, Fintype.sum_prod_type,
    Fintype.sum_bool, selectRow, fourthCoefficient, mixCoefficient,
    Bool.false_eq_true, if_false, if_true, star_add, star_mul]
  ring

section Integrals

variable [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
variable (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]

theorem fourth_mixing_relation (a c : n) (hac : a ≠ c) (b d f h : n) :
    fourth μ a b a d a f a h =
      fourth μ a b c d a f c h + fourth μ a b c d c f a h := by
  have hi := integral_mul_left_eq_self (μ := μ)
    (fourthIntegrand a b a d a f a h) (mixUnitary a c hac)
  have heq : (fun U => fourthIntegrand a b a d a f a h (mixUnitary a c hac * U)) =
      fun U => ∑ s : FourBits, fourthCoefficient s * fourthIntegrand
        (selectRow a c s.1) b (selectRow a c s.2.1) d
        (selectRow a c s.2.2.1) f (selectRow a c s.2.2.2) h U :=
    funext (mix_fourth_expansion a c hac b d f h)
  rw [heq, integral_finset_sum _ (fun s _ =>
    (integrable_fourth μ _ _ _ _ _ _ _ _).const_mul (fourthCoefficient s))] at hi
  simp only [integral_const_mul] at hi
  change (∑ s : FourBits, fourthCoefficient s * fourth μ
    (selectRow a c s.1) b (selectRow a c s.2.1) d
    (selectRow a c s.2.2.1) f (selectRow a c s.2.2.2) h) =
      fourth μ a b a d a f a h at hi
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, selectRow,
    Bool.false_eq_true, if_false, if_true] at hi
  simp [fourth_unmatched, hac, Ne.symm hac] at hi
  rw [fourth_same_row μ c a b d f h,
    fourth_direct_rows μ c a a c b d f h (Ne.symm hac) hac,
    fourth_cross_rows μ c a a c b d f h (Ne.symm hac) hac] at hi
  norm_num [fourthCoefficient, mixCoefficient] at hi
  ring_nf at hi
  simp only [Complex.I_sq, show Complex.I ^ 4 = 1 by norm_num [pow_succ]] at hi
  linear_combination -2 * hi

theorem fourth_sum_direct (a b d f h : n) :
    (∑ c : n, fourth μ a b c d a f c h) =
      (if b = f ∧ d = h then (Fintype.card n : ℂ)⁻¹ else 0) := by
  calc
    _ = ∫ U, ∑ c : n, fourthIntegrand a b c d a f c h U ∂μ := by
      rw [integral_finset_sum _ (fun c _ => integrable_fourth μ a b c d a f c h)]
      rfl
    _ = ∫ U : Matrix.unitaryGroup n ℂ,
        (U a b * star (U a f)) * (if d = h then 1 else 0) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with U
      rw [← unitary_column_sum U d h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      unfold fourthIntegrand
      ring
    _ = _ := by
      rw [integral_mul_const, haar_entry_product]
      by_cases hbf : b = f <;> by_cases hdh : d = h <;> simp [hbf, hdh]

theorem fourth_sum_cross (a b d f h : n) :
    (∑ c : n, fourth μ a b c d c f a h) =
      (if b = h ∧ d = f then (Fintype.card n : ℂ)⁻¹ else 0) := by
  calc
    _ = ∫ U, ∑ c : n, fourthIntegrand a b c d c f a h U ∂μ := by
      rw [integral_finset_sum _ (fun c _ => integrable_fourth μ a b c d c f a h)]
      rfl
    _ = ∫ U : Matrix.unitaryGroup n ℂ,
        (U a b * star (U a h)) * (if d = f then 1 else 0) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with U
      rw [← unitary_column_sum U d f, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      unfold fourthIntegrand
      ring
    _ = _ := by
      rw [integral_mul_const, haar_entry_product]
      by_cases hbh : b = h <;> by_cases hdf : d = f <;> simp [hbh, hdf]

theorem fourth_direct_equation (a c : n) (hac : a ≠ c) (b d f h : n) :
    (Fintype.card n : ℂ) * fourth μ a b c d a f c h +
      fourth μ a b c d c f a h =
        if b = f ∧ d = h then (Fintype.card n : ℂ)⁻¹ else 0 := by
  rw [← fourth_sum_direct μ a b d f h]
  have ht (x : n) : fourth μ a b x d a f x h =
      fourth μ a b c d a f c h +
        if x = a then fourth μ a b c d c f a h else 0 := by
    by_cases hxa : x = a
    · subst x
      simp only [ite_true]
      exact fourth_mixing_relation μ a c hac b d f h
    · rw [fourth_direct_rows μ a x a c b d f h (Ne.symm hxa) hac]
      simp [hxa]
  rw [Finset.sum_congr rfl (fun x _ => ht x)]
  simp [Finset.sum_add_distrib]

theorem fourth_cross_equation (a c : n) (hac : a ≠ c) (b d f h : n) :
    fourth μ a b c d a f c h +
      (Fintype.card n : ℂ) * fourth μ a b c d c f a h =
        if b = h ∧ d = f then (Fintype.card n : ℂ)⁻¹ else 0 := by
  rw [← fourth_sum_cross μ a b d f h]
  have ht (x : n) : fourth μ a b x d x f a h =
      fourth μ a b c d c f a h +
        if x = a then fourth μ a b c d a f c h else 0 := by
    by_cases hxa : x = a
    · subst x
      simp only [ite_true]
      rw [fourth_mixing_relation μ a c hac b d f h, add_comm]
    · rw [fourth_cross_rows μ a x a c b d f h (Ne.symm hxa) hac]
      simp [hxa]
  rw [Finset.sum_congr rfl (fun x _ => ht x)]
  simp [Finset.sum_add_distrib, add_comm]

def pairDelta (b f d h : n) : ℂ := if b = f ∧ d = h then 1 else 0

/-- Both surviving row-pair coefficients are determined by genuine column
orthogonality. This is the dimension-two Weingarten linear system, solved
without any supplied moment or commutant formula. -/
theorem fourth_distinct_coefficients (hn : 2 ≤ Fintype.card n)
    (a c : n) (hac : a ≠ c) (b d f h : n) :
    fourth μ a b c d a f c h =
      ((Fintype.card n : ℂ) * pairDelta b f d h - pairDelta b h d f) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1)) ∧
    fourth μ a b c d c f a h =
      ((Fintype.card n : ℂ) * pairDelta b h d f - pairDelta b f d h) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1)) := by
  let N : ℂ := Fintype.card n
  let B := fourth μ a b c d a f c h
  let C := fourth μ a b c d c f a h
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast (by omega : Fintype.card n ≠ 0)
  have hden : N ^ 2 - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [N]
    exact_mod_cast (by nlinarith : (Fintype.card n) ^ 2 ≠ 1)
  have h₁ : N * B + C = pairDelta b f d h / N := by
    simpa only [N, B, C, pairDelta, div_eq_mul_inv, ite_mul, one_mul, zero_mul] using
      fourth_direct_equation μ a c hac b d f h
  have h₂ : B + N * C = pairDelta b h d f / N := by
    simpa only [N, B, C, pairDelta, div_eq_mul_inv, ite_mul, one_mul, zero_mul] using
      fourth_cross_equation μ a c hac b d f h
  have h₁' : N ^ 2 * B + N * C = pairDelta b f d h := by
    calc
      _ = N * (N * B + C) := by ring
      _ = _ := by rw [h₁]; field_simp
  have h₂' : N * B + N ^ 2 * C = pairDelta b h d f := by
    calc
      _ = N * (B + N * C) := by ring
      _ = _ := by rw [h₂]; field_simp
  change B = (N * pairDelta b f d h - pairDelta b h d f) / (N * (N ^ 2 - 1)) ∧
    C = (N * pairDelta b h d f - pairDelta b f d h) / (N * (N ^ 2 - 1))
  constructor
  · apply (eq_div_iff (mul_ne_zero hN hden)).2
    linear_combination N * h₁' - h₂'
  · apply (eq_div_iff (mul_ne_zero hN hden)).2
    linear_combination N * h₂' - h₁'

/-- The complete fourth unitary-entry moment for arbitrary finite dimension
at least two, derived from normalized left invariance on the actual group.
The two row pairings and two column pairings give the usual four terms. -/
theorem haar_fourth_moment (hn : 2 ≤ Fintype.card n) (a b c d e f g h : n) :
    (∫ U : Matrix.unitaryGroup n ℂ,
      U a b * U c d * star (U e f) * star (U g h) ∂μ) =
    ((if a = e ∧ c = g then
        (Fintype.card n : ℂ) * pairDelta b f d h - pairDelta b h d f else 0) +
      (if a = g ∧ c = e then
        (Fintype.card n : ℂ) * pairDelta b h d f - pairDelta b f d h else 0)) /
      ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1)) := by
  change fourth μ a b c d e f g h = _
  by_cases hac : a = c
  · subst c
    by_cases hae : a = e
    · subst e
      by_cases hag : a = g
      · subst g
        obtain ⟨i, j, hij⟩ : ∃ i j : n, i ≠ j :=
          Fintype.one_lt_card_iff.mp (show 1 < Fintype.card n by omega)
        have hj : ∃ j : n, a ≠ j := by
          by_cases hai : a = i
          · exact ⟨j, hai ▸ hij⟩
          · exact ⟨i, hai⟩
        obtain ⟨j, haj⟩ := hj
        have hc := fourth_distinct_coefficients μ hn a j haj b d f h
        rw [fourth_mixing_relation μ a j haj b d f h, hc.1, hc.2]
        simp only [and_self, ite_true]
        rw [add_div]
      · rw [fourth_unmatched μ a b a d a f g h (by simp [hag])]
        simp [hag]
    · rw [fourth_unmatched μ a b a d e f g h (by simp [hae])]
      simp [hae]
  · by_cases hd : a = e ∧ c = g
    · rcases hd with ⟨hae, hcg⟩
      subst e
      subst g
      rw [(fourth_distinct_coefficients μ hn a c hac b d f h).1]
      simp [hac]
    · by_cases hx : a = g ∧ c = e
      · rcases hx with ⟨hag, hce⟩
        subst g
        subst e
        rw [(fourth_distinct_coefficients μ hn a c hac b d f h).2]
        simp [hac]
      · rw [fourth_unmatched μ a b c d e f g h (by simp [hd, hx])]
        simp [hd, hx]

end Integrals

end Research.HaarFourthMoment
