import Research.QuantumRawBorn
import Research.QuantumRecordHistory

/-!
# The actual complete raw after-layer instrument

Each Kraus operator is the original full-site output projector times the
actual chronological unitary block of its physical layer. Completeness is
derived from one-site projector resolution and embedded gate unitarity.
-/

namespace Research.QuantumRawInstrument

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.HaarBornLaw Research.BrickworkMasks
open Research.BrickworkRecords Research.QuantumVertexRegister
open Research.QuantumBrickworkChronology Research.QuantumWireCoefficient
open Research.QuantumGraphRecords Research.QuantumRawBorn
open Research.QuantumRawLayerEvolution Research.BrickworkPrefixSchedule
open Research.InstrumentTree Research.QuantumRecordHistory

section UnitaryBlock

variable {q : ℕ} {Q S R : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq S]

noncomputable def unitaryBlockMatrix
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (start : ℕ) : ℕ → Matrix Q Q ℂ
  | 0 => 1
  | k + 1 => embeddedGate (e (start + k)) (U (start + k)) * unitaryBlockMatrix e U start k

theorem unitaryBlock_eq_mulVec
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (start k : ℕ)
    (ψ : R → Q → ℂ) (r : R) :
    unitaryBlock e U start ψ k r = unitaryBlockMatrix e U start k *ᵥ ψ r := by
  induction k with
  | zero => simp [unitaryBlock, unitaryBlockMatrix]
  | succ k ih =>
    funext z
    simp only [unitaryBlock, unitaryBlockMatrix]
    rw [ih, Matrix.mulVec_mulVec]

theorem unitaryBlockMatrix_unitary [Fintype S]
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (hU : ∀ j, (U j).conjTranspose * U j = 1) (start k : ℕ) :
    (unitaryBlockMatrix e U start k).conjTranspose * unitaryBlockMatrix e U start k = 1 := by
  induction k with
  | zero => simp [unitaryBlockMatrix]
  | succ k ih =>
    rw [unitaryBlockMatrix, Matrix.conjTranspose_mul]
    calc
      _ = (unitaryBlockMatrix e U start k).conjTranspose *
          ((embeddedGate (e (start + k)) (U (start + k))).conjTranspose *
            embeddedGate (e (start + k)) (U (start + k))) * unitaryBlockMatrix e U start k := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [embeddedGate_unitary _ _ (hU _), Matrix.mul_one, ih]

end UnitaryBlock

section SiteProjector

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ}

noncomputable def siteProjector (η : I → Bool) (a : (i : I) → SlotLabel q (η i)) :
    Matrix (I → Fin q) (I → Fin q) ℂ :=
  Matrix.diagonal (fun z => ∏ i, projectorCoeff (slotOption (η i) (a i)) (z i))

theorem site_projector_resolution (η : I → Bool) (z : I → Fin q) :
    (∑ a : (i : I) → SlotLabel q (η i),
      star (∏ i, projectorCoeff (slotOption (η i) (a i)) (z i)) *
        (∏ i, projectorCoeff (slotOption (η i) (a i)) (z i))) = 1 := by
  classical
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : SlotLabel q (η i)) =>
    star (projectorCoeff (slotOption (η i) a) (z i)) *
      projectorCoeff (slotOption (η i) a) (z i))]
  simp only [slot_projector_complete, Finset.prod_const_one]

theorem siteProjector_complete (η : I → Bool) :
    (∑ a : (i : I) → SlotLabel q (η i), (siteProjector η a).conjTranspose * siteProjector η a) = 1 := by
  classical
  ext z w
  simp only [siteProjector, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.sum_apply, Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply]
  by_cases hzw : z = w
  · subst w
    simpa using site_projector_resolution η z
  · simp [hzw]

end SiteProjector

variable {n T q : ℕ}

def rawMaskAt (σ : Opportunity (2 * n) T → Bool) (t : ℕ) (i : Fin (2 * n)) : Bool :=
  if ht : t < T then σ (⟨t, ht⟩, i) else false

abbrev RawLayerLabel (q : ℕ) (σ : Opportunity (2 * n) T → Bool) (t : ℕ) :=
  (i : Fin (2 * n)) → SlotLabel q (rawMaskAt σ t i)

noncomputable def layerUnitary (hn : 0 < n) (hT : 0 < T)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (t : ℕ) :
    Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ :=
  unitaryBlockMatrix (circuitBasis hn hT) (circuitGates hn hT U)
    (gateCountBefore n T t) (gateCountBefore n T (t + 1) - gateCountBefore n T t)

theorem layerUnitary_unitary (hn : 0 < n) (hT : 0 < T)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (t : ℕ) :
    (layerUnitary hn hT U t).conjTranspose * layerUnitary hn hT U t = 1 := by
  apply unitaryBlockMatrix_unitary
  intro j
  exact (U (gateAt hn hT j)).prop.1

noncomputable def rawLayerKraus (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (a : RawLayerLabel q σ t) :
    Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ :=
  siteProjector (rawMaskAt σ t) a * layerUnitary hn hT U t

/-- The actual original full-site projected layer is complete. No local
instrument normalization or completeness premise is supplied. -/
theorem rawLayerKraus_complete (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (t : ℕ) :
    (∑ a : RawLayerLabel q σ t,
      (rawLayerKraus hn hT σ U t a).conjTranspose * rawLayerKraus hn hT σ U t a) = 1 := by
  calc
    _ = (layerUnitary hn hT U t).conjTranspose *
        (∑ a : RawLayerLabel q σ t,
          (siteProjector (rawMaskAt σ t) a).conjTranspose * siteProjector (rawMaskAt σ t) a) *
          layerUnitary hn hT U t := by
      simp only [rawLayerKraus, Matrix.conjTranspose_mul, Finset.mul_sum,
        Finset.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [siteProjector_complete, Matrix.mul_one, layerUnitary_unitary]

noncomputable def rawLayerInstrument (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    Instrument (RawLayerLabel q σ) (fun _ => Fin (2 * n) → Fin q) :=
  fun t _ a => rawLayerKraus hn hT σ U t a

theorem rawLayerInstrument_complete (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (t : ℕ) :
    CompleteAt (rawLayerInstrument hn hT σ U) t := by
  intro h
  exact rawLayerKraus_complete hn hT σ U t

noncomputable def literalCircuitKraus (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    ℕ → Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ
  | 0 => 1
  | t + 1 => Matrix.diagonal (fun z =>
      if ht : t < T then rawLayerFactor σ r ⟨t, ht⟩ z else 1) *
      layerUnitary hn hT U t * literalCircuitKraus hn hT σ r U t

theorem literalLayerAmplitude_eq_Kraus {R : Type*} (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) (t : ℕ) (a : R) :
    literalLayerAmplitude hn hT σ r U ψ t a = literalCircuitKraus hn hT σ r U t *ᵥ ψ a := by
  induction t with
  | zero => simp [literalLayerAmplitude, literalCircuitKraus]
  | succ t ih =>
    funext z
    simp only [literalLayerAmplitude, literalCircuitKraus]
    rw [unitaryBlock_eq_mulVec, ih]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    rfl

theorem referenceCoefficient_none_eq_identity (hT : 0 < T) :
    referenceCoefficient (q := q) hT (fun _ => none) =
      ((rootDim q)⁻¹ ^ (2 * n)) •
        (1 : Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ) := by
  classical
  funext r z
  unfold referenceCoefficient
  rw [edgeProduct_diagonal]
  simp [edgeScales, edgeProjectors, edgeScale, projectorCoeff,
    Matrix.smul_apply, Matrix.one_apply]

theorem mulVec_referenceCoefficient_none (hT : 0 < T)
    (K : Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    (K *ᵥ referenceCoefficient hT (fun _ => none) r) z =
      ((rootDim q)⁻¹ ^ (2 * n)) * K z r := by
  rw [referenceCoefficient_none_eq_identity]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_comm]

/-- Equality of full Kraus operators follows from the already proved
literal Bell-input branch equality and its nonzero scalar normalization.
It therefore applies to every input state and every untouched reference. -/
theorem literalCircuitKraus_repeated (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    literalCircuitKraus (by omega : 0 < n) hT σ (repeatRecord hT σ r) U T =
      networkKraus (circuitBasis (by omega : 0 < n) hT) (circuitGates (by omega : 0 < n) hT U)
        (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r))
        (Fintype.card (GateIndex n T)) := by
  ext z a
  have h := literal_repeated_eq_effective_physical hn hT hq σ r U a z
  rw [literalLayerAmplitude_eq_Kraus, physicalAmplitude_eq_networkKraus,
    mulVec_referenceCoefficient_none, mulVec_referenceCoefficient_none] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (rootDim_ne_zero hq))) h

theorem literalCircuitKraus_inconsistent (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (hr : ¬ Consistent hT σ r)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    literalCircuitKraus (by omega : 0 < n) hT σ r U T = 0 := by
  ext z a
  have h := literal_inconsistent_zero hn hT hq σ r hr U a z
  rw [literalLayerAmplitude_eq_Kraus, mulVec_referenceCoefficient_none] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero (rootDim_ne_zero hq)))

/-- Exact original/effective physical trajectory identity for an arbitrary
matrix of input/reference coefficients, including encoded and product inputs. -/
theorem literal_repeated_any_input {R : Type*} (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) :
    literalLayerAmplitude (by omega : 0 < n) hT σ (repeatRecord hT σ r) U ψ T =
      physicalAmplitude (circuitBasis (by omega : 0 < n) hT) (circuitGates (by omega : 0 < n) hT U)
        (circuitLabels (by omega : 0 < n) hT (effectiveLabels hT σ r)) ψ
        (Fintype.card (GateIndex n T)) := by
  funext a z
  rw [literalLayerAmplitude_eq_Kraus, literalCircuitKraus_repeated hn hT hq,
    physicalAmplitude_eq_networkKraus]

theorem literal_inconsistent_any_input {R : Type*} (hn : 2 ≤ n) (hT : 0 < T) (hq : 0 < q)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (hr : ¬ Consistent hT σ r)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) :
    literalLayerAmplitude (by omega : 0 < n) hT σ r U ψ T = 0 := by
  funext a z
  rw [literalLayerAmplitude_eq_Kraus, literalCircuitKraus_inconsistent hn hT hq σ r hr U]
  simp

end Research.QuantumRawInstrument
