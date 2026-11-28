import Research.HaarBornLaw
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The actual joint gate-and-record probability law

The gate parameters are a finite array of genuine unitary matrices. The
record weight is computed by the physical projected circuit, and its
measurability is derived from the finite matrix operations. The resource
density uses the independently contracted Choi network and its fixed-mask
auxiliary prior. Their equality is an equality of measures on the actual
gate-and-record space, with normalization derived from local unitarity.
-/

namespace Research.HaarBornMeasure

open scoped BigOperators
open MeasureTheory Research.HaarChoiCore Research.HaarBornLaw

abbrev GateArray (q G : ℕ) := Fin G → Matrix.unitaryGroup (Pair q) ℂ

/-- Only the supplied finite gates act. The identity extension is irrelevant
at the selected horizon and makes the existing circuit recurrence usable. -/
noncomputable def gateSequence {q G : ℕ} (U : GateArray q G) (n : ℕ) : Gate q :=
  if hn : n < G then (U ⟨n, hn⟩).val else 1

theorem gateSequence_unitary {q G : ℕ} (U : GateArray q G) (n : ℕ) :
    (gateSequence U n).conjTranspose * gateSequence U n = 1 := by
  unfold gateSequence
  split_ifs with hn
  · exact (U ⟨n, hn⟩).prop.1
  · simp

theorem continuous_gateSequence_entry {q G : ℕ} (n : ℕ) (a b : Pair q) :
    Continuous (fun U : GateArray q G => gateSequence U n a b) := by
  unfold gateSequence
  split_ifs with hn
  · exact (continuous_unitary_entry a b).comp (continuous_apply (⟨n, hn⟩ : Fin G))
  · exact continuous_const

/-- Continuity of each computed amplitude follows by induction over the
actual gate applications and finite sums, not from an assumed regularity
of a probability kernel. -/
theorem continuous_physicalAmplitude {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [DecidableEq S] (e : ℕ → Q ≃ Pair q × S)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) (n : ℕ) (r : R) (z : Q) :
    Continuous (fun U : GateArray q G => physicalAmplitude e (gateSequence U) m ψ n r z) := by
  induction n generalizing z with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [physicalAmplitude, physicalStep, Matrix.mulVec, dotProduct, embeddedGate]
    exact continuous_const.mul (continuous_finset_sum _ (fun w _ =>
      ((continuous_gateSequence_entry n (e n z).1 (e n w).1).mul continuous_const).mul
        (ih w)))

noncomputable def physicalWeight {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq S] (η : Mask G)
    (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ)
    (U : GateArray q G) (r : Record q η) : ℝ :=
  amplitudeWeight (physicalAmplitude e (gateSequence U) (labelArray η r) ψ G)

noncomputable def resourceWeight {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] (η : Mask G)
    (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ)
    (U : GateArray q G) (r : Record q η) : ℝ :=
  uniformPrior q η *
    amplitudeWeight (resourceAmplitude e (gateSequence U) (labelArray η r) ψ G)

theorem physicalWeight_nonneg {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq S] (η : Mask G)
    (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ)
    (U : GateArray q G) (r : Record q η) :
    0 ≤ physicalWeight η e ψ U r := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem resourceWeight_eq_physicalWeight {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq S]
    (hq : 0 < q) (η : Mask G) (e : ℕ → Q ≃ Pair q × S)
    (ψ : R → Q → ℂ) (U : GateArray q G) (r : Record q η) :
    resourceWeight η e ψ U r = physicalWeight η e ψ U r := by
  have h := restored_record_weight hq e (gateSequence U) (labelArray η r) ψ G
  rw [labelArray_recordCount η r] at h
  exact h

theorem continuous_physicalWeight {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq S] (η : Mask G)
    (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ) (r : Record q η) :
    Continuous (fun U : GateArray q G => physicalWeight η e ψ U r) := by
  unfold physicalWeight amplitudeWeight
  exact continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun z _ =>
    Complex.continuous_normSq.comp (continuous_physicalAmplitude e (labelArray η r) ψ G i z)))

section Measurability

variable {q G : ℕ}
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

theorem measurable_gateSequence_entry (n : ℕ) (a b : Pair q) :
    Measurable (fun U : GateArray q G => gateSequence U n a b) := by
  unfold gateSequence
  split_ifs with hn
  · exact (continuous_unitary_entry a b).measurable.comp
      (measurable_pi_apply (⟨n, hn⟩ : Fin G))
  · exact measurable_const

theorem measurable_physicalAmplitude {Q S R : Type*}
    [Fintype Q] [DecidableEq S] (e : ℕ → Q ≃ Pair q × S)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) (n : ℕ) (r : R) (z : Q) :
    Measurable (fun U : GateArray q G => physicalAmplitude e (gateSequence U) m ψ n r z) := by
  induction n generalizing z with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [physicalAmplitude, physicalStep, Matrix.mulVec, dotProduct, embeddedGate]
    exact measurable_const.mul (Finset.measurable_sum _ (fun w _ =>
      ((measurable_gateSequence_entry n (e n z).1 (e n w).1).mul measurable_const).mul
        (ih w)))

theorem measurable_physicalWeight_fixed {Q S R : Type*}
    [Fintype Q] [Fintype R] [DecidableEq S] (η : Mask G)
    (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ) (r : Record q η) :
    Measurable (fun U : GateArray q G => physicalWeight η e ψ U r) := by
  unfold physicalWeight amplitudeWeight
  exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun z _ =>
    Complex.continuous_normSq.measurable.comp
      (measurable_physicalAmplitude e (labelArray η r) ψ G i z)))

end Measurability

theorem physicalWeight_sum {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ)
    (U : GateArray q G) :
    (∑ r : Record q η, physicalWeight η e ψ U r) = amplitudeWeight ψ := by
  exact fixedMask_physical_mass η e (gateSequence U) ψ
    (fun n _ => gateSequence_unitary U n)

section Measures

variable {q G : ℕ} {Q S R : Type*}
variable [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (ψ : R → Q → ℂ)
variable [MeasurableSpace (Record q η)] [MeasurableSingletonClass (Record q η)]

omit [Fintype S] [DecidableEq Q] in
theorem measurable_physicalWeight :
    Measurable (fun p : GateArray q G × Record q η => physicalWeight η e ψ p.1 p.2) := by
  exact measurable_from_prod_countable_left (measurable_physicalWeight_fixed η e ψ)

noncomputable def bornJoint (μ : Measure (GateArray q G)) :
    Measure (GateArray q G × Record q η) :=
  (μ.prod Measure.count).withDensity
    (fun p => ENNReal.ofReal (physicalWeight η e ψ p.1 p.2))

noncomputable def resourceJoint (μ : Measure (GateArray q G)) :
    Measure (GateArray q G × Record q η) :=
  (μ.prod Measure.count).withDensity
    (fun p => ENNReal.ofReal (resourceWeight η e ψ p.1 p.2))

omit [DecidableEq Q] [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
  [MeasurableSingletonClass (Record q η)] in
/-- Equality on every measurable event, not merely equality of totalized
integral expressions. Both densities come from their actual circuit
definitions and use exactly the same fixed-mask record space. -/
theorem resourceJoint_eq_bornJoint (hq : 0 < q) (μ : Measure (GateArray q G)) :
    resourceJoint η e ψ μ = bornJoint η e ψ μ := by
  unfold resourceJoint bornJoint
  congr 1
  funext p
  rw [resourceWeight_eq_physicalWeight hq]

/-- The genuine Born density has mass one, using the proved same-record
normalization and derived joint measurability. -/
theorem bornJoint_isProbability (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (hψ : amplitudeWeight ψ = 1) : IsProbabilityMeasure (bornJoint η e ψ μ) := by
  constructor
  rw [bornJoint, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_physicalWeight η e ψ).ennreal_ofReal.aemeasurable]
  have hi (U : GateArray q G) :
      (∫⁻ r : Record q η, ENNReal.ofReal (physicalWeight η e ψ U r) ∂Measure.count) = 1 := by
    rw [lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun r _ => physicalWeight_nonneg η e ψ U r),
      physicalWeight_sum η e ψ U, hψ, ENNReal.ofReal_one]
  simp_rw [hi]
  simp

theorem resourceJoint_isProbability (hq : 0 < q)
    (μ : Measure (GateArray q G)) [IsProbabilityMeasure μ]
    (hψ : amplitudeWeight ψ = 1) : IsProbabilityMeasure (resourceJoint η e ψ μ) := by
  rw [resourceJoint_eq_bornJoint η e ψ hq μ]
  exact bornJoint_isProbability η e ψ μ hψ

/-- Independent normalized unitary gate measures include the product Haar
experiment. Left invariance is not needed for normalization or restoration;
it is used separately by the proved Haar moment/POVM theorems. -/
theorem productGate_joint_probability (hq : 0 < q)
    (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
    (hψ : amplitudeWeight ψ = 1) :
    IsProbabilityMeasure (bornJoint η e ψ (Measure.pi (fun _ : Fin G => μ))) ∧
    IsProbabilityMeasure (resourceJoint η e ψ (Measure.pi (fun _ : Fin G => μ))) ∧
    resourceJoint η e ψ (Measure.pi (fun _ : Fin G => μ)) =
      bornJoint η e ψ (Measure.pi (fun _ : Fin G => μ)) := by
  exact ⟨bornJoint_isProbability η e ψ _ hψ,
    resourceJoint_isProbability η e ψ hq _ hψ,
    resourceJoint_eq_bornJoint η e ψ hq _⟩

end Measures

end Research.HaarBornMeasure
