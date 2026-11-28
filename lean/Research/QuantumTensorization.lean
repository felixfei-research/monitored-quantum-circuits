import Research.QuantumCutCore
import Research.QuantumTraceNorm
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Finite spectator lifting for actual scalar measurement maps

The spectator is retained as matrix indices, so the estimate uses the
genuine entrywise Hilbert--Schmidt square. No default matrix norm or
dimension-dependent comparison is inserted into the lifting argument.
-/

namespace Research.QuantumTensorization

open scoped BigOperators ENNReal
open MeasureTheory Research.QuantumCutCore

instance matrixMeasurableSpace (A B : Type*) : MeasurableSpace (Matrix A B ℂ) :=
  inferInstanceAs (MeasurableSpace (A → B → ℂ))

instance matrixBorelSpace (A B : Type*) [Fintype A] [Fintype B] :
    BorelSpace (Matrix A B ℂ) := inferInstanceAs (BorelSpace (A → B → ℂ))

instance matrixSecondCountableTopology (A B : Type*) [Fintype A] [Fintype B] :
    SecondCountableTopology (Matrix A B ℂ) :=
  inferInstanceAs (SecondCountableTopology (A → B → ℂ))

def matrixBlock {A B : Type*} (X : Mat (A × B)) (i j : B) : Mat A :=
  fun a b => X (a, i) (b, j)

def applyScalarMap {A B Ω : Type*} (Φ : Mat A → Ω → ℂ) (X : Mat (A × B))
    (ω : Ω) : Mat B := fun i j => Φ (matrixBlock X i j) ω

theorem integrable_applyScalarMap_hsSq {A B Ω : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Mat A → Ω → ℂ)
    (hInt : ∀ Z, Integrable (fun ω => Complex.normSq (Φ Z ω)) μ)
    (X : Mat (A × B)) : Integrable (fun ω => hsSq (applyScalarMap Φ X ω)) μ :=
  integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt (matrixBlock X i j)))

theorem hsSq_sum_blocks {A B : Type*} [Fintype A] [Fintype B] (X : Mat (A × B)) :
    hsSq X = ∑ i : B, ∑ j : B, hsSq (matrixBlock X i j) := by
  simp only [hsSq, Research.BornConservation.bornWeight, Fintype.sum_prod_type, matrixBlock]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ a : A, ∑ b : A, ∑ j : B, Complex.normSq (X (a, i) (b, j))) =
        ∑ a : A, ∑ j : B, ∑ b : A, Complex.normSq (X (a, i) (b, j)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ j : B, ∑ a : A, ∑ b : A, Complex.normSq (X (a, i) (b, j)) :=
      Finset.sum_comm

/-- Tensoring a scalar local measurement with any finite spectator preserves
its squared HS-to-L² bound. This is derived by the actual block formula and
finite integration. The scalar estimate is the explicit interface to the
separately derived Haar moment calculation. -/
theorem scalar_bound_with_spectator {A B Ω : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Mat A → Ω → ℂ) (γsq : ℝ)
    (hInt : ∀ Z, Integrable (fun ω => Complex.normSq (Φ Z ω)) μ)
    (hBound : ∀ Z, (∫ ω, Complex.normSq (Φ Z ω) ∂μ) ≤ γsq * hsSq Z)
    (X : Mat (A × B)) :
    (∫ ω, hsSq (applyScalarMap Φ X ω) ∂μ) ≤ γsq * hsSq X := by
  unfold applyScalarMap hsSq Research.BornConservation.bornWeight
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt _))]
  simp_rw [integral_finset_sum _ (fun j _ => hInt _)]
  have h : (∑ i : B, ∑ j : B,
      (∫ ω, Complex.normSq (Φ (matrixBlock X i j) ω) ∂μ)) ≤
      γsq * ∑ i : B, ∑ j : B, hsSq (matrixBlock X i j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hBound _
  rw [← hsSq_sum_blocks X] at h
  exact h

/-- Actual remaining register after eliminating a finite number of local
measurement factors. Its last factor is an arbitrary quantum spectator. -/
def Register (A B : Type u) : ℕ → Type u
  | 0 => B
  | k + 1 => A × Register A B k

instance registerFintype (A B : Type u) [Fintype A] [Fintype B] (k : ℕ) :
    Fintype (Register A B k) :=
  match k with
  | 0 => inferInstanceAs (Fintype B)
  | k + 1 => @instFintypeProd A (Register A B k) inferInstance (registerFintype A B k)

/-- Squared HS output averaged over the actual successive independent local
draws. This is a nested nonnegative expectation, hence remains well-defined
before any Fubini or integrability conversion. -/
noncomputable def tensorEnergy {A B : Type u} {Ω : Type v} [Fintype A] [Fintype B]
    [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Mat A → Ω → ℂ) :
    (k : ℕ) → Mat (Register A B k) → ℝ≥0∞
  | 0, X => ENNReal.ofReal (hsSq X)
  | k + 1, X => ∫⁻ ω, tensorEnergy μ Φ k (applyScalarMap Φ X ω) ∂μ

/-- Hilbert-space tensorization derived from the actual finite block action.
No multi-site norm estimate is a premise. The scalar estimate is the one
proved separately by Haar fourth-moment integration. -/
theorem tensorEnergy_bound {A B : Type u} {Ω : Type v} [Fintype A] [Fintype B]
    [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Mat A → Ω → ℂ) (γsq : ℝ)
    (hγ : 0 ≤ γsq)
    (hInt : ∀ Z, Integrable (fun ω => Complex.normSq (Φ Z ω)) μ)
    (hBound : ∀ Z, (∫ ω, Complex.normSq (Φ Z ω) ∂μ) ≤ γsq * hsSq Z)
    (k : ℕ) (X : Mat (Register A B k)) :
    tensorEnergy μ Φ k X ≤ ENNReal.ofReal γsq ^ k * ENNReal.ofReal (hsSq X) := by
  induction k with
  | zero => simp [tensorEnergy]
  | succ k ih =>
    change (∫⁻ ω, tensorEnergy μ Φ k (applyScalarMap Φ X ω) ∂μ) ≤ _
    have hb := scalar_bound_with_spectator μ Φ γsq hInt hBound X
    have hi := integrable_applyScalarMap_hsSq μ Φ hInt X
    have hl : (∫⁻ ω, ENNReal.ofReal (hsSq (applyScalarMap Φ X ω)) ∂μ) ≤
        ENNReal.ofReal γsq * ENNReal.ofReal (hsSq X) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun ω => hsSq_nonneg _))]
      simpa only [ENNReal.ofReal_mul hγ] using ENNReal.ofReal_le_ofReal hb
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal γsq ^ k *
          ENNReal.ofReal (hsSq (applyScalarMap Φ X ω)) ∂μ :=
        lintegral_mono (fun ω => ih (applyScalarMap Φ X ω))
      _ = ENNReal.ofReal γsq ^ k *
          ∫⁻ ω, ENNReal.ofReal (hsSq (applyScalarMap Φ X ω)) ∂μ :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal γsq ^ k *
          (ENNReal.ofReal γsq * ENNReal.ofReal (hsSq X)) := mul_le_mul_left' hl _
      _ = _ := by rw [pow_succ, mul_assoc]

def Samples (Ω : Type v) : ℕ → Type v
  | 0 => PUnit
  | k + 1 => Ω × Samples Ω k

instance samplesMeasurable (Ω : Type v) [MeasurableSpace Ω] (k : ℕ) :
    MeasurableSpace (Samples Ω k) :=
  match k with
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | k + 1 =>
    letI := samplesMeasurable Ω k
    inferInstanceAs (MeasurableSpace (Ω × Samples Ω k))

noncomputable def sampleMeasure {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) :
    (k : ℕ) → Measure (Samples Ω k)
  | 0 => Measure.dirac PUnit.unit
  | k + 1 => μ.prod (sampleMeasure μ k)

instance sampleMeasure_probability {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (sampleMeasure μ k) :=
  match k with
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | k + 1 =>
    letI := sampleMeasure_probability μ k
    inferInstanceAs (IsProbabilityMeasure (μ.prod (sampleMeasure μ k)))

/-- The actual matrix output after the k local scalar measurements. -/
def tensorOutput {A B : Type u} {Ω : Type v} (Φ : Mat A → Ω → ℂ) :
    (k : ℕ) → Mat (Register A B k) → Samples Ω k → Mat B
  | 0, X, _ => X
  | k + 1, X, ω => tensorOutput Φ k (applyScalarMap Φ X ω.1) ω.2

theorem applyScalarMap_isHermitian {A B Ω : Type*} (Φ : Mat A → Ω → ℂ)
    (hΦ : ∀ X ω, Φ X.conjTranspose ω = star (Φ X ω))
    (X : Mat (A × B)) (hX : X.IsHermitian) (ω : Ω) :
    (applyScalarMap Φ X ω).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hb : matrixBlock X j i = (matrixBlock X i j).conjTranspose := by
    ext a b
    exact (hX.apply (a, j) (b, i)).symm
  change star (Φ (matrixBlock X j i) ω) = Φ (matrixBlock X i j) ω
  rw [hb, hΦ, star_star]

theorem tensorOutput_isHermitian {A B : Type u} {Ω : Type v} (Φ : Mat A → Ω → ℂ)
    (hΦ : ∀ X ω, Φ X.conjTranspose ω = star (Φ X ω))
    (k : ℕ) (X : Mat (Register A B k)) (hX : X.IsHermitian) (ω : Samples Ω k) :
    (tensorOutput Φ k X ω).IsHermitian := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    exact ih (applyScalarMap Φ X ω.1) (applyScalarMap_isHermitian Φ hΦ X hX ω.1) ω.2

theorem measurable_applyScalarMap {A B Ω : Type*} [MeasurableSpace Ω]
    (Φ : Mat A → Ω → ℂ)
    (hΦ : Measurable (fun p : Mat A × Ω => Φ p.1 p.2)) :
    Measurable (fun p : Mat (A × B) × Ω => applyScalarMap Φ p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have hm : Measurable (fun p : Mat (A × B) × Ω => (matrixBlock p.1 i j, p.2)) := by
    apply Measurable.prodMk _ measurable_snd
    unfold matrixBlock
    fun_prop
  exact hΦ.comp hm

theorem measurable_tensorOutput {A B : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (Φ : Mat A → Ω → ℂ)
    (hΦ : Measurable (fun p : Mat A × Ω => Φ p.1 p.2)) (k : ℕ) :
    Measurable (fun p : Mat (Register A B k) × Samples Ω k => tensorOutput Φ k p.1 p.2) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    exact ih.comp (((measurable_applyScalarMap Φ hΦ).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))

theorem measurable_hsSq {A B : Type*} [Fintype A] [Fintype B] :
    Measurable (fun X : Matrix A B ℂ => hsSq X) := by
  unfold hsSq Research.BornConservation.bornWeight
  fun_prop

theorem measurable_traceNorm_hermitian {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (Y : Ω → Mat n) (hY : Measurable Y)
    (hHerm : ∀ ω, (Y ω).IsHermitian) : Measurable (fun ω => traceNorm (Y ω)) := by
  have hc : Continuous (fun Z : {Z : Mat n // Z.IsHermitian} => traceNorm Z.val) :=
    Research.QuantumTraceNorm.continuous_traceNorm_hermitian
      (fun Z : {Z : Mat n // Z.IsHermitian} => Z.val)
      continuous_subtype_val (fun Z => Z.property)
  have hsub : Measurable (fun ω => (⟨Y ω, hHerm ω⟩ : {Z : Mat n // Z.IsHermitian})) :=
    hY.subtype_mk
  have hcm : Measurable (fun Z : {Z : Mat n // Z.IsHermitian} => traceNorm Z.val) :=
    hc.measurable
  change Measurable ((fun Z : {Z : Mat n // Z.IsHermitian} => traceNorm Z.val) ∘
    (fun ω => (⟨Y ω, hHerm ω⟩ : {Z : Mat n // Z.IsHermitian})))
  exact hcm.comp hsub

theorem integrable_traceNorm_of_hsSq {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : Ω → Mat n) (hY : Measurable Y) (hHerm : ∀ ω, (Y ω).IsHermitian)
    (hHS : Integrable (fun ω => hsSq (Y ω)) μ) :
    Integrable (fun ω => traceNorm (Y ω)) μ := by
  apply (((integrable_const (1 : ℝ)).add hHS).const_mul (Real.sqrt (Fintype.card n))).mono'
    (measurable_traceNorm_hermitian Y hY hHerm).aestronglyMeasurable
  filter_upwards [] with ω
  change ‖traceNorm (Y ω)‖ ≤ Real.sqrt (Fintype.card n) * (1 + hsSq (Y ω))
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  have hs := hsSq_nonneg (Y ω)
  have hr : Real.sqrt (hsSq (Y ω)) ≤ 1 + hsSq (Y ω) := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (hsSq (Y ω))]
  exact (traceNorm_le_sqrt_card_mul_hs _).trans
    (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))

/-- Tonelli identifies the sequential computation with the true product
law of the independent local outcomes. -/
theorem tensorEnergy_eq_product_integral {A B : Type u} {Ω : Type v}
    [Fintype A] [Fintype B] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Φ : Mat A → Ω → ℂ)
    (hΦ : Measurable (fun p : Mat A × Ω => Φ p.1 p.2))
    (k : ℕ) (X : Mat (Register A B k)) :
    tensorEnergy μ Φ k X = ∫⁻ ω, ENNReal.ofReal (hsSq (tensorOutput Φ k X ω))
      ∂sampleMeasure μ k := by
  induction k with
  | zero => simp [tensorEnergy, tensorOutput, sampleMeasure]
  | succ k ih =>
    have hm : Measurable (fun ω : Samples Ω (k + 1) =>
        ENNReal.ofReal (hsSq (tensorOutput Φ (k + 1) X ω))) :=
      (measurable_hsSq.comp ((measurable_tensorOutput Φ hΦ (k + 1)).comp
        (measurable_const.prodMk measurable_id))).ennreal_ofReal
    calc
      _ = ∫⁻ ω, ∫⁻ ν, ENNReal.ofReal
          (hsSq (tensorOutput Φ k (applyScalarMap Φ X ω) ν))
          ∂sampleMeasure μ k ∂μ := lintegral_congr (fun ω => ih (applyScalarMap Φ X ω))
      _ = _ := (lintegral_prod (μ := μ) (ν := sampleMeasure μ k)
        (fun ω => ENNReal.ofReal (hsSq (tensorOutput Φ (k + 1) X ω)))
          hm.aemeasurable).symm

end Research.QuantumTensorization
