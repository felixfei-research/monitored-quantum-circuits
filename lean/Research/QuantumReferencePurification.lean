import Research.QuantumPurification
import Research.QuantumSpectralBorn
import Research.QuantumEncoderLaw

/-!
# The true largest reference eigenvalue on an arbitrary finite basis

The one-eigenvalue Ky Fan mass is proved to be the greatest actual
Hermitian eigenvalue. Its Born submartingale property follows directly
from attained matrix effects and exact reference-marginal conservation.
-/

namespace Research.QuantumReferencePurification

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.QuantumCutCore Research.QuantumRecoveryMatrix
open Research.BornConservation Research.InstrumentTree Research.QuantumPurification
open Research.SpectralKyFan Research.QuantumSpectralBorn Research.QuantumInstrumentTransfer
open Research.QuantumEncoderLaw

variable {R Q : Type*} [Fintype R] [DecidableEq R] [Fintype Q]

noncomputable def referenceLargest (C : Matrix R Q ℂ) : ℝ :=
  conditionalSchmidtMass C.transpose 1

theorem referenceLargest_nonneg (C : Matrix R Q ℂ) : 0 ≤ referenceLargest C :=
  conditionalSchmidtMass_nonneg _ _

theorem referenceLargest_le_one (C : Matrix R Q ℂ) : referenceLargest C ≤ 1 :=
  conditionalSchmidtMass_le_one _ _

theorem weighted_referenceLargest (C : Matrix R Q ℂ) :
    bornWeight C * referenceLargest C = schmidtMass C.transpose 1 := by
  have h := born_weight_conditionalSchmidtMass C.transpose 1
  rw [hsSq_transpose] at h
  exact h

/-- The observable is exactly the greatest eigenvalue of the actual
normalized reference marginal, including the zero-branch convention. -/
theorem referenceLargest_isGreatest (hR : 0 < Fintype.card R) (C : Matrix R Q ℂ) :
    IsGreatest (Set.range (normalizedReference_posSemidef C).isHermitian.eigenvalues)
      (referenceLargest C) := by
  classical
  have h1 : 1 ≤ Fintype.card R := hR
  have he : referenceLargest C =
      kyFan (normalizedReference C) (normalizedReference_posSemidef C) 1 h1 := by
    simp only [referenceLargest, conditionalSchmidtMass,
      normalizedPhysicalMarginal_transpose, min_eq_left h1]
  rw [he, kyFan]
  obtain ⟨W, hW, hmax⟩ := topSum_attained
    (normalizedReference_posSemidef C).isHermitian.eigenvalues 1 h1
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hW
  simp only [Finset.sum_singleton] at hmax
  refine ⟨⟨i, hmax⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  simpa only [Finset.sum_singleton] using subset_sum_le_topSum
    (normalizedReference_posSemidef C).isHermitian.eigenvalues 1 h1 {j} (by simp)

theorem measurable_referenceLargest : Measurable (referenceLargest (R := R) (Q := Q)) := by
  have ht : Continuous (fun C : Matrix R Q ℂ => C.transpose) := by fun_prop
  exact (measurable_conditionalSchmidtMass (R := Q) (n := R) 1).comp ht.measurable

/-- Actual finite Kraus branching makes the largest reference eigenvalue
a Born-weighted submartingale. No convexity premise is supplied. -/
theorem instrument_referenceLargest_mean {O H : Type*}
    [DecidableEq Q] [Fintype O] [Fintype H]
    (C : Matrix R Q ℂ) (K : H → Matrix O Q ℂ)
    (hcomplete : ∑ h, (K h).conjTranspose * K h = 1) :
    bornWeight C * referenceLargest C ≤
      ∑ h, bornWeight (branch C (K h)) * referenceLargest (branch C (K h)) := by
  classical
  rw [weighted_referenceLargest]
  simp_rw [weighted_referenceLargest]
  unfold schmidtMass
  simp_rw [physicalMarginal_transpose]
  obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect
    (reference C) (Matrix.posSemidef_self_mul_conjTranspose C)
    (min 1 (Fintype.card R)) (min_le_right _ _)
  calc
    _ = realTrace (P * reference C) := hvalue.symm
    _ = ∑ h, realTrace (P * reference (branch C (K h))) := by
      rw [← sum_reference_branch C K hcomplete, Matrix.mul_sum]
      simp [realTrace, Matrix.trace_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro h _
      exact effect_le_kyFan _ _ _ _ P hP hP1 htr.le

section History

variable {A : ℕ → Type*} [∀ t, Fintype (A t)]
variable {S : ℕ → Type*} [∀ t, Fintype (S t)] [∀ t, DecidableEq (S t)]

noncomputable def referenceTrajectoryLargest (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (t : ℕ) (h : History A t) : ℝ := referenceLargest (amplitude C K t h)

noncomputable def referenceHitProbability (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (a : ℝ) (N : ℕ) : ℝ :=
  hitMass (fun t h => bornWeight (amplitude C K t h)) (referenceTrajectoryLargest C K) a N

theorem reference_maximal_bound (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (a : ℝ) (N : ℕ) (hcomplete : ∀ t, t < N → CompleteAt K t) :
    a * referenceHitProbability C K a N ≤
      ∑ h : History A N, bornWeight (amplitude C K N h) * referenceLargest (amplitude C K N h) := by
  apply finite_history_maximal_bound
  · exact fun _ _ _ => bornWeight_nonneg _
  · exact fun _ => referenceLargest_nonneg _
  · intro t ht h
    exact sum_bornWeight_branch (amplitude C K t h) (K t h) (hcomplete t ht h)
  · intro t ht h
    exact instrument_referenceLargest_mean (amplitude C K t h) (K t h) (hcomplete t ht h)

theorem reference_hit_probability_le (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    {a : ℝ} (ha : 0 < a) (N : ℕ) (hcomplete : ∀ t, t < N → CompleteAt K t) :
    referenceHitProbability C K a N ≤
      (∑ h : History A N, bornWeight (amplitude C K N h) * referenceLargest (amplitude C K N h)) / a := by
  apply (le_div_iff₀ ha).mpr
  simpa only [mul_comm a] using reference_maximal_bound C K a N hcomplete

omit [∀ t, DecidableEq (S t)] in
theorem referenceHitProbability_nonneg (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (a : ℝ) (N : ℕ) : 0 ≤ referenceHitProbability C K a N := by
  classical
  exact Finset.sum_nonneg (fun h _ => by
    dsimp [referenceHitProbability, hitMass]
    split_ifs
    · exact bornWeight_nonneg _
    · rfl)

theorem referenceHitProbability_le_mass (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (a : ℝ) (N : ℕ) (hcomplete : ∀ t, t < N → CompleteAt K t) :
    referenceHitProbability C K a N ≤ bornWeight C := by
  classical
  calc
    _ ≤ ∑ h : History A N, bornWeight (amplitude C K N h) := by
      apply Finset.sum_le_sum
      intro h _
      split_ifs
      · rfl
      · exact bornWeight_nonneg _
    _ = _ := total_bornWeight C K N hcomplete

end History

end Research.QuantumReferencePurification
