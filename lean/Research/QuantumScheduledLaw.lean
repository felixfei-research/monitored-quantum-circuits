import Research.QuantumGraphRecords
import Research.QuantumGateMeasure

/-!
# The actual sorted-gate law and its exact effective record space

The chronological schedule preserves the independent gate product measure.
Each measured outgoing wire is identified with its unique scheduled gate
and side, giving a bijection with the dependent physical outcome records.
-/

namespace Research.QuantumScheduledLaw

open scoped BigOperators
open MeasureTheory Research.HaarChoiCore Research.HaarBornLaw
open Research.HaarBornMeasure Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.BrickworkGraphMask Research.BrickworkRecords
open Research.QuantumVertexRegister Research.BrickworkSchedule
open Research.QuantumWireCoefficient Research.QuantumBrickworkChronology

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ}

noncomputable def scheduledGateArray {Ω : Type} [MeasurableSpace Ω] :
    (GateIndex n T → Ω) ≃ᵐ (Fin (Fintype.card (GateIndex n T)) → Ω) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card (GateIndex n T)) => Ω)
    (schedule n T).symm

@[simp] theorem scheduledGateArray_apply {Ω : Type} [MeasurableSpace Ω]
    (U : GateIndex n T → Ω) (j : Fin (Fintype.card (GateIndex n T))) :
    scheduledGateArray U j = U (schedule n T j) := by
  simpa only [Equiv.symm_apply_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Ω)
      (schedule n T).symm U (schedule n T j)

theorem scheduledGateArray_preserving {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (scheduledGateArray (n := n) (T := T))
      (Measure.pi (fun _ : GateIndex n T => μ))
      (Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)) :=
  measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)
    (schedule n T).symm

theorem scheduled_gateSequence [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    (hn : 0 < n) (hT : 0 < T) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (j : ℕ) (hj : j < Fintype.card (GateIndex n T)) :
    gateSequence (scheduledGateArray U) j = circuitGates hn hT U j := by
  simp only [gateSequence, scheduledGateArray_apply, circuitGates,
    gateAt, dif_pos hj]

def slotMask {I : Type} (η : I → Bool × Bool) (s : I × Bool) : Bool :=
  if s.2 then (η s.1).2 else (η s.1).1

def slotFrom (b : Bool) (f : b = true → Fin q) : SlotLabel q b := by
  cases b with
  | false => exact PUnit.unit
  | true => exact f rfl

def slotValue (b : Bool) (a : SlotLabel q b) (h : b = true) : Fin q := by
  cases h
  exact a

@[simp] theorem slotValue_slotFrom (b : Bool) (f : b = true → Fin q) (h : b = true) :
    slotValue b (slotFrom b f) h = f h := by
  cases h
  rfl

@[simp] theorem slotFrom_slotValue (b : Bool) (a : SlotLabel q b) :
    slotFrom b (fun h => slotValue b a h) = a := by
  cases b with
  | false => change (PUnit.unit : PUnit) = a; exact Subsingleton.elim _ _
  | true => rfl

theorem slotOption_slotFrom (b : Bool) (f : b = true → Fin q) :
    slotOption b (slotFrom b f) = if h : b = true then some (f h) else none := by
  cases b <;> rfl

def slotRecordEquiv (q : ℕ) {I : Type} (η : I → Bool × Bool) :
    ({s : I × Bool // slotMask η s = true} → Fin q) ≃
      ((i : I) → SlotLabel q (η i).1 × SlotLabel q (η i).2) where
  toFun f i :=
    (slotFrom (η i).1 (fun h => f ⟨(i, false), h⟩),
      slotFrom (η i).2 (fun h => f ⟨(i, true), h⟩))
  invFun r s := if hb : s.val.2 = true then
    slotValue (η s.val.1).2 (r s.val.1).2 (by simpa only [slotMask, hb, if_true] using s.property)
    else slotValue (η s.val.1).1 (r s.val.1).1
      (by simpa only [slotMask, hb, if_false] using s.property)
  left_inv f := by
    funext s
    rcases s with ⟨⟨i, b⟩, hs⟩
    cases b <;> simp only [Bool.false_eq_true, dif_neg, not_false_eq_true, dif_pos,
      slotValue_slotFrom]
  right_inv r := by
    funext i
    apply Prod.ext
    · exact slotFrom_slotValue (η i).1 (r i).1
    · exact slotFrom_slotValue (η i).2 (r i).2

noncomputable def scheduledEdge (hT : 0 < T)
    (s : Fin (Fintype.card (GateIndex n T)) × Bool) : RealEdge (2 * n) T :=
  toArrival hT (.inr (wireOfGate (schedule n T s.1) s.2))

theorem scheduledEdge_injective (hT : 0 < T) :
    Function.Injective (scheduledEdge (n := n) hT) := by
  intro a b h
  have hw := Sum.inr.inj ((wireInventoryEquiv hT).symm.injective h)
  have hg := congrArg (fun w : Wire (2 * n) T => (gateOfWire w, sideOfWire w)) hw
  simp only [gateOfWire_wireOfGate, sideOfWire_wireOfGate] at hg
  exact (Equiv.prodCongr (schedule n T) (Equiv.refl Bool)).injective hg

noncomputable def scheduledMask (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    Mask (Fintype.card (GateIndex n T)) := fun j =>
  (graphMask hT σ (scheduledEdge hT (j, false)),
    graphMask hT σ (scheduledEdge hT (j, true)))

theorem slotMask_scheduledMask (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (s : Fin (Fintype.card (GateIndex n T)) × Bool) :
    slotMask (scheduledMask hT σ) s = graphMask hT σ (scheduledEdge hT s) := by
  rcases s with ⟨j, b⟩
  cases b <;> rfl

noncomputable def measuredSlotMap (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (s : {s : Fin (Fintype.card (GateIndex n T)) × Bool //
      slotMask (scheduledMask hT σ) s = true}) : EffectiveMeasured hT σ :=
  ⟨scheduledEdge hT s.val, (slotMask_scheduledMask hT σ s.val).symm.trans s.property⟩

theorem measuredSlotMap_bijective (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    Function.Bijective (measuredSlotMap hT σ) := by
  constructor
  · intro a b h
    exact Subtype.ext (scheduledEdge_injective hT (congrArg Subtype.val h))
  · intro e
    obtain ⟨d, hd⟩ := (wireInventoryEquiv hT).symm.surjective e.val
    cases d with
    | inl i =>
      have he := e.property
      rw [← hd, graphMask_reference] at he
      contradiction
    | inr w =>
      let s : Fin (Fintype.card (GateIndex n T)) × Bool :=
        ((schedule n T).symm (gateOfWire w), sideOfWire w)
      have hs : scheduledEdge hT s = e.val := by
        simpa only [scheduledEdge, s, Equiv.apply_symm_apply,
          wireOfGate_gateOfWire] using hd
      refine ⟨⟨s, ?_⟩, Subtype.ext hs⟩
      rw [slotMask_scheduledMask, hs]
      exact e.property

noncomputable def measuredSlotEquiv (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    {s : Fin (Fintype.card (GateIndex n T)) × Bool //
      slotMask (scheduledMask hT σ) s = true} ≃ EffectiveMeasured hT σ :=
  Equiv.ofBijective (measuredSlotMap hT σ) (measuredSlotMap_bijective hT σ)

noncomputable def effectiveRecordEquiv (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    EffectiveRecord q hT σ ≃ Record q (scheduledMask hT σ) :=
  (Equiv.arrowCongr (measuredSlotEquiv hT σ).symm (Equiv.refl (Fin q))).trans
    (slotRecordEquiv q (scheduledMask hT σ))

theorem effectiveRecordEquiv_apply (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT σ) (j : Fin (Fintype.card (GateIndex n T))) :
    effectiveRecordEquiv hT σ r j =
      (slotFrom (scheduledMask hT σ j).1
        (fun h => r ⟨scheduledEdge hT (j, false), h⟩),
       slotFrom (scheduledMask hT σ j).2
        (fun h => r ⟨scheduledEdge hT (j, true), h⟩)) := rfl

theorem effectiveRecordEquiv_labels (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (j : ℕ) (hj : j < Fintype.card (GateIndex n T)) :
    labelArray (scheduledMask hT σ) (effectiveRecordEquiv hT σ r) j =
      circuitLabels hn hT (effectiveLabels hT σ r) j := by
  simp only [labelArray, dif_pos hj, effectiveRecordEquiv_apply, slotOption_slotFrom]
  simp only [circuitLabels, gateAt, dif_pos hj, outgoingLabels, effectiveLabels,
    scheduledMask, scheduledEdge]

theorem measured_slots_card {I : Type} [Fintype I] (η : I → Bool × Bool) :
    Fintype.card {s : I × Bool // slotMask η s = true} =
      ∑ i, ((η i).1.toNat + (η i).2.toNat) := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [slotMask, if_true, Bool.false_eq_true, if_false]
  cases h₁ : (η i).1 <;> cases h₂ : (η i).2 <;> simp

theorem scheduled_measuredCount (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    measuredCount (scheduledMask hT σ) = Fintype.card (EffectiveMeasured hT σ) := by
  rw [← Fintype.card_congr (measuredSlotEquiv hT σ), measured_slots_card]
  rfl

theorem scheduled_uniformPrior (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool) :
    uniformPrior q (scheduledMask hT σ) =
      ((q : ℝ) ^ Fintype.card (EffectiveMeasured hT σ))⁻¹ := by
  rw [uniformPrior, scheduled_measuredCount]

theorem physicalAmplitude_scheduled [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    {R : Type*} (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) :
    physicalAmplitude (circuitBasis hn hT) (gateSequence (scheduledGateArray U))
        (labelArray (scheduledMask hT σ) (effectiveRecordEquiv hT σ r)) ψ
        (Fintype.card (GateIndex n T)) =
      physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (circuitLabels hn hT (effectiveLabels hT σ r)) ψ
        (Fintype.card (GateIndex n T)) := by
  suffices h : ∀ m, m ≤ Fintype.card (GateIndex n T) →
      physicalAmplitude (circuitBasis hn hT) (gateSequence (scheduledGateArray U))
        (labelArray (scheduledMask hT σ) (effectiveRecordEquiv hT σ r)) ψ m =
      physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (circuitLabels hn hT (effectiveLabels hT σ r)) ψ m from h _ le_rfl
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : m < Fintype.card (GateIndex n T) := hm
    simp only [physicalAmplitude]
    rw [scheduled_gateSequence hn hT U m hm', effectiveRecordEquiv_labels hn hT σ r m hm',
      ih (Nat.le_of_lt hm')]

noncomputable def scheduledCoordinates {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] :
    ((GateIndex n T → Ω) × V) ≃ᵐ ((Fin (Fintype.card (GateIndex n T)) → Ω) × V) :=
  MeasurableEquiv.prodCongr scheduledGateArray (MeasurableEquiv.refl V)

theorem scheduledCoordinates_preserving {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure V) [SFinite ν] :
    MeasurePreserving (scheduledCoordinates (n := n) (T := T))
      ((Measure.pi (fun _ : GateIndex n T => μ)).prod ν)
      ((Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod ν) :=
  (scheduledGateArray_preserving μ).prod (MeasurePreserving.id ν)

theorem integral_scheduledCoordinates {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure V) [SFinite ν]
    (f : (Fin (Fintype.card (GateIndex n T)) → Ω) × V → ℝ) :
    (∫ z, f (scheduledGateArray z.1, z.2)
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) =
      ∫ z, f z ∂(Measure.pi (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod ν :=
  (scheduledCoordinates_preserving μ ν).integral_comp' f

theorem integral_record_outer {G R V : Type} [MeasurableSpace G]
    [MeasurableSpace R] [Fintype R] [MeasurableSingletonClass R] [MeasurableSpace V]
    (μ : Measure G) [SFinite μ] (ν : Measure V) [SFinite ν]
    (f : (G × R) × V → ℝ) (hf : Integrable f ((μ.prod Measure.count).prod ν)) :
    (∫ z, f z ∂(μ.prod Measure.count).prod ν) =
      ∑ r : R, ∫ z, f ((z.1, r), z.2) ∂μ.prod ν := by
  let e : ((G × R) × V) ≃ᵐ R × (G × V) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : G × R ≃ᵐ R × G)
      (MeasurableEquiv.refl V)).trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((μ.prod Measure.count).prod ν)
      (Measure.count.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc Measure.count μ ν).comp
      ((Measure.measurePreserving_swap (μ := μ) (ν := Measure.count)).prod
        (MeasurePreserving.id ν))
  let g : R × (G × V) → ℝ := fun z => f ((z.2.1, z.1), z.2.2)
  have hg : Integrable g (Measure.count.prod (μ.prod ν)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp hf
  have hi := he.integral_comp' g
  rw [integral_prod _ hg, integral_count] at hi
  exact hi

theorem integral_scheduled_records {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure V) [SFinite ν]
    (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    [MeasurableSpace (Record q (scheduledMask hT σ))]
    [MeasurableSingletonClass (Record q (scheduledMask hT σ))]
    (f : ((Fin (Fintype.card (GateIndex n T)) → Ω) ×
      Record q (scheduledMask hT σ)) × V → ℝ)
    (hf : Integrable f (((Measure.pi
      (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count).prod ν)) :
    (∫ z, f z ∂((Measure.pi
      (fun _ : Fin (Fintype.card (GateIndex n T)) => μ)).prod Measure.count).prod ν) =
      ∑ r : EffectiveRecord q hT σ,
        ∫ z, f ((scheduledGateArray z.1, effectiveRecordEquiv hT σ r), z.2)
          ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
  rw [integral_record_outer _ ν f hf]
  rw [← (effectiveRecordEquiv hT σ).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  exact (integral_scheduledCoordinates μ ν
    (fun z => f ((z.1, effectiveRecordEquiv hT σ r), z.2))).symm

end Research.QuantumScheduledLaw
