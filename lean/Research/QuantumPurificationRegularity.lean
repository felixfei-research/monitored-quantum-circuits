import Research.QuantumTemporalSpectralTransfer

/-!
# Measurability of actual spectral means and finite-prefix purification events

The observable families are calculated from the literal matrix recurrence.
The first-hit event is a finite union along the actual history tree.
-/

namespace Research.QuantumPurificationRegularity

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.BornConservation Research.InstrumentTree Research.QuantumCutCore
open Research.QuantumEncoderLaw Research.QuantumSpectralBorn Research.QuantumInstrumentTransfer
open Research.QuantumReferencePurification Research.QuantumTemporalSpectralTransfer
open Research.QuantumPurification Research.QuantumTensorization Research.SpectralKyFan

section Marginals

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Equality with the physical, rather than only purifying-reference,
largest eigenvalue, for every actual square coefficient matrix. -/
theorem referenceLargest_eq_physical (C : Mat Q) :
    referenceLargest C = conditionalSchmidtMass C 1 := by
  have he : schmidtMass C.transpose 1 = schmidtMass C 1 := by
    unfold schmidtMass
    simp only [physicalMarginal_transpose]
    exact Research.QuantumKyFanTransport.kyFan_actual_marginals_finite C _ _ _
  calc
    _ = (hsSq C.transpose)⁻¹ * schmidtMass C.transpose 1 :=
      conditionalSchmidtMass_eq C.transpose 1
    _ = (hsSq C)⁻¹ * schmidtMass C 1 := by rw [hsSq_transpose, he]
    _ = _ := (conditionalSchmidtMass_eq C 1).symm

theorem physicalLargest_isGreatest (hQ : 0 < Fintype.card Q) (C : Mat Q) :
    IsGreatest (Set.range (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues)
      (referenceLargest C) := by
  classical
  have h1 : 1 ≤ Fintype.card Q := hQ
  have he : referenceLargest C = kyFan (normalizedPhysicalMarginal C)
      (normalizedPhysicalMarginal_posSemidef C) 1 h1 := by
    simp only [referenceLargest_eq_physical, conditionalSchmidtMass, min_eq_left h1]
  rw [he, kyFan]
  obtain ⟨W, hW, hmax⟩ := topSum_attained
    (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues 1 hQ
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hW
  simp only [Finset.sum_singleton] at hmax
  refine ⟨⟨i, hmax⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  simpa only [Finset.sum_singleton] using subset_sum_le_topSum
    (normalizedPhysicalMarginal_posSemidef C).isHermitian.eigenvalues 1 hQ {j} (by simp)

end Marginals

variable {Ω R : Type*} [MeasurableSpace Ω] [Fintype R] [DecidableEq R]
variable {A S : ℕ → Type*} [∀ t, Fintype (A t)] [∀ t, Fintype (S t)]
variable (C : Ω → Matrix R (S 0) ℂ) (K : Ω → Instrument A S)

omit [DecidableEq R] [∀ t, Fintype (A t)] in
theorem measurable_amplitude (hC : Measurable C)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a)) (t : ℕ) (h : History A t) :
    Measurable (fun ω => amplitude (C ω) (K ω) t h) := by
  induction t with
  | zero => exact hC
  | succ t ih =>
    rcases h with ⟨h, a⟩
    have hb : Measurable (fun p : Matrix R (S t) ℂ × Matrix (S (t + 1)) (S t) ℂ =>
        branch p.1 p.2) :=
      (show Continuous (fun p : Matrix R (S t) ℂ × Matrix (S (t + 1)) (S t) ℂ =>
        branch p.1 p.2) by unfold branch; fun_prop).measurable
    exact hb.comp' ((ih h).prodMk (hK t h a))

variable [∀ t, DecidableEq (S t)]

omit [∀ t, DecidableEq (S t)] in
theorem measurable_referenceHitProbability (hC : Measurable C)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a)) (a : ℝ) (N : ℕ) :
    Measurable (fun ω => referenceHitProbability (C ω) (K ω) a N) := by
  classical
  have hx (t : ℕ) (h : History A t) : Measurable
      (fun ω => referenceTrajectoryLargest (C ω) (K ω) t h) :=
    measurable_referenceLargest.comp' (measurable_amplitude C K hC hK t h)
  have hh (t : ℕ) (h : History A t) : MeasurableSet
      {ω | hasHit (referenceTrajectoryLargest (C ω) (K ω)) a t h} := by
    induction t with
    | zero => exact measurableSet_le measurable_const (hx 0 h)
    | succ t ih =>
      rcases h with ⟨h, b⟩
      exact (ih h).union (measurableSet_le measurable_const (hx (t + 1) (h, b)))
  unfold referenceHitProbability hitMass
  apply Finset.measurable_sum
  intro h _
  apply Measurable.ite (hh N h) _ measurable_const
  exact measurable_hsSq.comp' (measurable_amplitude C K hC hK N h)

omit C [Fintype R] [DecidableEq R] in
theorem measurable_referenceSpectrumMean (C₀ : Ω → Mat (S 0)) (hC : Measurable C₀)
    (hK : ∀ t h a, Measurable (fun ω => K ω t h a)) (N r : ℕ) :
    Measurable (fun ω => referenceSpectrumMean (C₀ ω) (K ω) N r) := by
  simp only [referenceSpectrumMean, weighted_reference_schmidtMass]
  apply Finset.measurable_sum
  intro h _
  have ht : Continuous (fun C : Matrix (S 0) (S N) ℂ => C.transpose) := by fun_prop
  exact (continuous_schmidtMass (R := S N) (n := S 0) r).measurable.comp'
    (ht.measurable.comp' (measurable_amplitude C₀ K hC hK N h))

end Research.QuantumPurificationRegularity
