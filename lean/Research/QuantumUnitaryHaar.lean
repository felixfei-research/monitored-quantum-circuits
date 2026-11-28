import Research.HaarChoiCore
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# A concrete normalized Haar measure on each finite unitary group

Compactness follows from closed unitarity equations and the proved entry
bound. Haar measure normalized on the entire compact group is therefore an
actual probability measure, including the auxiliary compression group.
-/

namespace Research.QuantumUnitaryHaar

open MeasureTheory TopologicalSpace
open scoped Matrix.Norms.Elementwise

variable {A : Type} [Fintype A] [DecidableEq A]

theorem unitaryGroup_isCompact :
    IsCompact (Matrix.unitaryGroup A ℂ : Set (Matrix A A ℂ)) := by
  have hc : IsClosed (Matrix.unitaryGroup A ℂ : Set (Matrix A A ℂ)) := by
    change IsClosed {M : Matrix A A ℂ | M ∈ Matrix.unitaryGroup A ℂ}
    simp only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Matrix A A ℂ) 1).of_isClosed_subset hc
  intro M hM
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    entrywise_sup_norm_bound_of_unitary hM

instance unitaryCompactSpace : CompactSpace (Matrix.unitaryGroup A ℂ) :=
  isCompact_iff_compactSpace.mp unitaryGroup_isCompact

instance unitarySecondCountable : SecondCountableTopology (Matrix.unitaryGroup A ℂ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

variable [MeasurableSpace (Matrix.unitaryGroup A ℂ)] [BorelSpace (Matrix.unitaryGroup A ℂ)]

noncomputable def normalizedHaar : Measure (Matrix.unitaryGroup A ℂ) :=
  Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup A ℂ))

instance normalizedHaar_isProbability : IsProbabilityMeasure (normalizedHaar (A := A)) where
  measure_univ := by
    exact Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Matrix.unitaryGroup A ℂ)))

instance normalizedHaar_leftInvariant : (normalizedHaar (A := A)).IsMulLeftInvariant :=
  inferInstanceAs (Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup A ℂ))).IsMulLeftInvariant

end Research.QuantumUnitaryHaar
