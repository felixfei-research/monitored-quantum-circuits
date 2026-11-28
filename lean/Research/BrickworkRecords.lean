import Research.BrickworkGraphMask
import Research.BornConservation

/-!
# Exact consistent-record reduction on physical measurement intervals

An effective measured wire has one label. Its raw record repeats that label
at every measured opportunity in its actual ownership fiber. This is a
bijection onto all consistent records; every other record has zero projector
coefficient for every wire configuration.
-/

namespace Research.BrickworkRecords

attribute [local instance] Classical.propDecidable

open scoped BigOperators
open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkGraphMask
open Research.MaskPushforward Research.BornConservation

variable {L T q : ℕ}

abbrev RawMeasured (σ : Opportunity L T → Bool) := {o : Opportunity L T // σ o = true}
abbrev EffectiveMeasured (hT : 0 < T) (σ : Opportunity L T → Bool) :=
  {e : RealEdge L T // graphMask hT σ e = true}
abbrev RawRecord (q : ℕ) (σ : Opportunity L T → Bool) := RawMeasured σ → Fin q
abbrev EffectiveRecord (q : ℕ) (hT : 0 < T) (σ : Opportunity L T → Bool) :=
  EffectiveMeasured hT σ → Fin q

def measuredOwner (hT : 0 < T) (σ : Opportunity L T → Bool)
    (o : RawMeasured σ) : EffectiveMeasured hT σ :=
  ⟨graphOwner hT o.val, by
    simp only [graphMask, effective, anyMeasured, decide_eq_true_eq]
    exact ⟨⟨o.val, rfl⟩, o.property⟩⟩

theorem measuredOwner_surjective (hT : 0 < T) (σ : Opportunity L T → Bool) :
    Function.Surjective (measuredOwner hT σ) := by
  intro e
  have he : ∃ o : Fiber (graphOwner hT) e.val, σ o.val = true := by
    simpa only [graphMask, effective, anyMeasured, decide_eq_true_eq] using e.property
  obtain ⟨o, ho⟩ := he
  exact ⟨⟨o.val, ho⟩, Subtype.ext o.property⟩

noncomputable def representative (hT : 0 < T) (σ : Opportunity L T → Bool)
    (e : EffectiveMeasured hT σ) : RawMeasured σ :=
  (measuredOwner_surjective hT σ e).choose

@[simp] theorem measuredOwner_representative (hT : 0 < T) (σ : Opportunity L T → Bool)
    (e : EffectiveMeasured hT σ) : measuredOwner hT σ (representative hT σ e) = e :=
  (measuredOwner_surjective hT σ e).choose_spec

def Consistent (hT : 0 < T) (σ : Opportunity L T → Bool) (r : RawRecord q σ) : Prop :=
  ∀ x y, graphOwner hT x.val = graphOwner hT y.val → r x = r y

def repeatRecord (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) : RawRecord q σ := fun o => r (measuredOwner hT σ o)

theorem repeatRecord_consistent (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) : Consistent hT σ (repeatRecord hT σ r) := by
  intro x y h
  exact congrArg r (Subtype.ext h)

/-- The actual effective outcome assigns a label precisely on the measured
physical bonds; never-measured reference bonds receive `none`. -/
noncomputable def effectiveLabels (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) (e : RealEdge L T) : Option (Fin q) :=
  if h : graphMask hT σ e = true then some (r ⟨e, h⟩) else none

theorem effectiveLabels_isSome (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) (e : RealEdge L T) :
    (effectiveLabels hT σ r e).isSome = graphMask hT σ e := by
  unfold effectiveLabels
  by_cases h : graphMask hT σ e = true
  · simp [h]
  · simp only [dif_neg h, Option.isSome_none]
    exact (Bool.eq_false_iff.mpr h).symm

theorem effectiveLabels_reference (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) (i : Fin L) :
    effectiveLabels hT σ r
      ((Research.BrickworkWireEquiv.wireInventoryEquiv hT).symm (.inl i)) = none := by
  simp [effectiveLabels, graphMask_reference]

/-- This is the full outcome-record bijection, including intervals with
one or two opportunities and never-measured reference bonds. -/
noncomputable def consistentRecordEquiv (hT : 0 < T) (σ : Opportunity L T → Bool) :
    {r : RawRecord q σ // Consistent hT σ r} ≃ EffectiveRecord q hT σ where
  toFun r e := r.val (representative hT σ e)
  invFun r := ⟨repeatRecord hT σ r, repeatRecord_consistent hT σ r⟩
  left_inv r := by
    apply Subtype.ext
    funext o
    exact r.property _ o (congrArg Subtype.val (measuredOwner_representative hT σ _))
  right_inv r := by
    funext e
    exact congrArg r (measuredOwner_representative hT σ e)

noncomputable def rawProjectorFactor (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : RawRecord q σ) (x : RealEdge L T → Fin q) : ℂ :=
  ∏ o : RawMeasured σ, if x (graphOwner hT o.val) = r o then 1 else 0

noncomputable def effectiveProjectorFactor (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) (x : RealEdge L T → Fin q) : ℂ :=
  ∏ e : EffectiveMeasured hT σ, if x e.val = r e then 1 else 0

private theorem projector_product_indicator {I : Type*} [Fintype I] (P : I → Prop)
    [DecidablePred P] :
    (∏ i, if P i then (1 : ℂ) else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- All repeated projectors on an actual physical interval collapse to its
single effective projector, with exactly the same coefficient. -/
theorem repeated_projector_factor (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : EffectiveRecord q hT σ) (x : RealEdge L T → Fin q) :
    rawProjectorFactor hT σ (repeatRecord hT σ r) x = effectiveProjectorFactor hT σ r x := by
  rw [rawProjectorFactor, effectiveProjectorFactor, projector_product_indicator,
    projector_product_indicator]
  congr 1
  apply propext
  constructor
  · intro h e
    obtain ⟨o, rfl⟩ := measuredOwner_surjective hT σ e
    exact h o
  · intro h o
    exact h (measuredOwner hT σ o)

/-- Every inconsistent repeated record vanishes pointwise, before any gate
average, state normalization, or probability estimate. -/
theorem inconsistent_projector_factor_zero (hT : 0 < T) (σ : Opportunity L T → Bool)
    (r : RawRecord q σ) (hr : ¬ Consistent hT σ r) (x : RealEdge L T → Fin q) :
    rawProjectorFactor hT σ r x = 0 := by
  rw [rawProjectorFactor, projector_product_indicator]
  apply if_neg
  intro h
  apply hr
  intro a b hab
  exact (h a).symm.trans ((congrArg x hab).trans (h b))

section Amplitudes

variable {R Q : Type*}

/-- The same unmeasured wire coefficient is used in both record models.
The projectors act on the actual ownership fibers, before summing wires. -/
noncomputable def rawAmplitude (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ) (r : RawRecord q σ) : Matrix R Q ℂ :=
  ∑ x, rawProjectorFactor hT σ r x • ψ x

noncomputable def effectiveAmplitude (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ)
    (r : EffectiveRecord q hT σ) : Matrix R Q ℂ :=
  ∑ x, effectiveProjectorFactor hT σ r x • ψ x

theorem repeated_amplitude (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ)
    (r : EffectiveRecord q hT σ) :
    rawAmplitude hT σ ψ (repeatRecord hT σ r) = effectiveAmplitude hT σ ψ r := by
  simp only [rawAmplitude, effectiveAmplitude, repeated_projector_factor]

theorem inconsistent_amplitude_zero (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ)
    (r : RawRecord q σ) (hr : ¬ Consistent hT σ r) : rawAmplitude hT σ ψ r = 0 := by
  simp only [rawAmplitude, inconsistent_projector_factor_zero hT σ r hr,
    zero_smul, Finset.sum_const_zero]

/-- Exact finite record pushforward for every function vanishing on the
zero amplitude. Inconsistent raw records disappear by a proved identity;
consistent records are neither omitted nor counted more than once. -/
theorem record_sum_exact {V : Type*} [AddCommMonoid V]
    (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ)
    (F : Matrix R Q ℂ → V) (hF : F 0 = 0) :
    (∑ r : RawRecord q σ, F (rawAmplitude hT σ ψ r)) =
      ∑ r : EffectiveRecord q hT σ, F (effectiveAmplitude hT σ ψ r) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (Consistent hT σ)
    (fun r => F (rawAmplitude hT σ ψ r))]
  have hz : (∑ r : {r : RawRecord q σ // ¬ Consistent hT σ r},
      F (rawAmplitude hT σ ψ r.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    rw [inconsistent_amplitude_zero hT σ ψ r.val r.property, hF]
  rw [hz, add_zero]
  apply Fintype.sum_equiv (consistentRecordEquiv hT σ)
  intro r
  congr 1
  have hr : repeatRecord hT σ (consistentRecordEquiv hT σ r) = r.val :=
    congrArg Subtype.val ((consistentRecordEquiv hT σ).left_inv r)
  rw [← hr, repeated_amplitude]

/-- The complete Born distribution is preserved, including every
impossible raw record and every effective outcome. -/
theorem sum_bornWeight_exact [Fintype R] [Fintype Q]
    (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ) :
    (∑ r : RawRecord q σ, bornWeight (rawAmplitude hT σ ψ r)) =
      ∑ r : EffectiveRecord q hT σ, bornWeight (effectiveAmplitude hT σ ψ r) := by
  exact record_sum_exact hT σ ψ bornWeight (by simp [bornWeight])

/-- Every conditional-marginal statistic has the same Born-weighted mean.
Its value on a zero-probability branch can be arbitrary. -/
theorem born_observable_exact [Fintype R] [Fintype Q]
    (hT : 0 < T) (σ : Opportunity L T → Bool)
    (ψ : (RealEdge L T → Fin q) → Matrix R Q ℂ)
    (F : Matrix R R ℂ → ℝ) :
    (∑ r : RawRecord q σ, bornWeight (rawAmplitude hT σ ψ r) *
      F (normalizedReference (rawAmplitude hT σ ψ r))) =
      ∑ r : EffectiveRecord q hT σ, bornWeight (effectiveAmplitude hT σ ψ r) *
        F (normalizedReference (effectiveAmplitude hT σ ψ r)) := by
  exact record_sum_exact hT σ ψ
    (fun C => bornWeight C * F (normalizedReference C)) (by simp [bornWeight])

end Amplitudes

end Research.BrickworkRecords
