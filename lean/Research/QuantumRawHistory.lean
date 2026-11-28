import Research.QuantumRawInstrument

/-!
# Original site-time records and literal raw instrument histories

The history bijection retains exactly the original measured site outcomes.
The instrument amplitudes are identified with the literal physical layer
recursion before taking any Born weights or norm averages.
-/

namespace Research.QuantumRawHistory

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.HaarBornLaw Research.BrickworkMasks
open Research.BrickworkRecords Research.QuantumVertexRegister
open Research.QuantumBrickworkChronology Research.QuantumRawLayerEvolution
open Research.QuantumRawInstrument Research.InstrumentTree Research.QuantumRecordHistory

def slotRead {q : ℕ} {b : Bool} (h : b = true) (a : SlotLabel q b) : Fin q := by
  subst b
  exact a

def slotWrite {q : ℕ} (b : Bool) (f : b = true → Fin q) : SlotLabel q b := by
  cases b
  · exact PUnit.unit
  · exact f rfl

theorem slotWrite_read {q : ℕ} (b : Bool) (a : SlotLabel q b) :
    slotWrite b (fun h => slotRead h a) = a := by
  cases b
  · change PUnit.unit = a
    exact Subsingleton.elim _ _
  · rfl

theorem slotRead_write {q : ℕ} {b : Bool} (h : b = true) (f : b = true → Fin q) :
    slotRead h (slotWrite b f) = f h := by
  subst b
  rfl

def maskedSlotsEquiv {I : Type} {q : ℕ} (η : I → Bool) :
    ((i : I) → SlotLabel q (η i)) ≃ ({i : I // η i = true} → Fin q) where
  toFun a i := slotRead i.property (a i.val)
  invFun r i := slotWrite (η i) (fun h => r ⟨i, h⟩)
  left_inv a := by
    funext i
    exact slotWrite_read (η i) (a i)
  right_inv r := by
    funext i
    exact slotRead_write i.property _

theorem slotOption_write {q : ℕ} (b : Bool) (f : b = true → Fin q) :
    slotOption b (slotWrite b f) = if h : b = true then some (f h) else none := by
  cases b <;> rfl

theorem slotOption_masked_inverse {I : Type} {q : ℕ} (η : I → Bool)
    (r : {i : I // η i = true} → Fin q) (i : I) :
    slotOption (η i) ((maskedSlotsEquiv η).symm r i) =
      if h : η i = true then some (r ⟨i, h⟩) else none := by
  exact slotOption_write (η i) (fun h => r ⟨i, h⟩)

variable {n T q : ℕ}

@[simp] theorem rawMaskAt_fin (σ : Opportunity (2 * n) T → Bool)
    (t : Fin T) (i : Fin (2 * n)) : rawMaskAt σ t.val i = σ (t, i) := by
  simp only [rawMaskAt, dif_pos t.isLt]

def finiteLayerSlotsEquiv (σ : Opportunity (2 * n) T → Bool) :
    ((t : Fin T) → RawLayerLabel q σ t.val) ≃
      ((o : Opportunity (2 * n) T) → SlotLabel q (σ o)) where
  toFun a o := (Equiv.cast (congrArg (SlotLabel q) (rawMaskAt_fin σ o.1 o.2))) (a o.1 o.2)
  invFun r t i := (Equiv.cast (congrArg (SlotLabel q) (rawMaskAt_fin σ t i))).symm (r (t, i))
  left_inv a := by
    funext t i
    exact (Equiv.cast (congrArg (SlotLabel q) (rawMaskAt_fin σ t i))).symm_apply_apply (a t i)
  right_inv r := by
    funext o
    exact (Equiv.cast (congrArg (SlotLabel q) (rawMaskAt_fin σ o.1 o.2))).apply_symm_apply (r o)

def finiteRawRecordEquiv (σ : Opportunity (2 * n) T → Bool) :
    ((t : Fin T) → RawLayerLabel q σ t.val) ≃ RawRecord q σ :=
  (finiteLayerSlotsEquiv σ).trans (maskedSlotsEquiv σ)

def rawHistoryRecordEquiv (σ : Opportunity (2 * n) T → Bool) :
    History (RawLayerLabel q σ) T ≃ RawRecord q σ :=
  (historyRecordEquiv (RawLayerLabel q σ) T).trans (finiteRawRecordEquiv σ)

theorem slotOption_cast_symm {q : ℕ} {a b : Bool} (h : a = b) (x : SlotLabel q b) :
    slotOption a ((Equiv.cast (congrArg (SlotLabel q) h)).symm x) = slotOption b x := by
  subst b
  rfl

theorem finiteRawRecord_slotOption (σ : Opportunity (2 * n) T → Bool)
    (r : RawRecord q σ) (t : Fin T) (i : Fin (2 * n)) :
    slotOption (rawMaskAt σ t.val i) ((finiteRawRecordEquiv σ).symm r t i) =
      rawOpportunityLabels σ r (t, i) := by
  change slotOption (rawMaskAt σ t.val i)
    ((Equiv.cast (congrArg (SlotLabel q) (rawMaskAt_fin σ t i))).symm
      ((maskedSlotsEquiv σ).symm r (t, i))) = _
  rw [slotOption_cast_symm (rawMaskAt_fin σ t i), slotOption_masked_inverse]
  rfl

def historyOfRaw (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (k : ℕ) (hk : k ≤ T) : History (RawLayerLabel q σ) k :=
  (historyRecordEquiv (RawLayerLabel q σ) k).symm
    (fun j => (finiteRawRecordEquiv σ).symm r ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)

theorem historyOfRaw_succ (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (k : ℕ) (hk : k + 1 ≤ T) :
    historyOfRaw σ r (k + 1) hk =
      (historyOfRaw σ r k (by omega), (finiteRawRecordEquiv σ).symm r ⟨k, by omega⟩) := by
  apply (historyRecordEquiv (RawLayerLabel q σ) (k + 1)).injective
  simp only [historyOfRaw, Equiv.apply_symm_apply]
  change (fun j : Fin (k + 1) => (finiteRawRecordEquiv σ).symm r ⟨j.val, _⟩) =
    Fin.snoc
      ((historyRecordEquiv (RawLayerLabel q σ) k)
        ((historyRecordEquiv (RawLayerLabel q σ) k).symm
          (fun j => (finiteRawRecordEquiv σ).symm r ⟨j.val, _⟩)))
      ((finiteRawRecordEquiv σ).symm r ⟨k, _⟩)
  rw [Equiv.apply_symm_apply]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last, Fin.val_last]
  · simp only [Fin.snoc_castSucc, Fin.coe_castSucc]

theorem rawLayerKraus_record (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (t : Fin T) :
    rawLayerKraus hn hT σ U t.val ((finiteRawRecordEquiv σ).symm r t) =
      Matrix.diagonal (rawLayerFactor σ r t) * layerUnitary hn hT U t.val := by
  unfold rawLayerKraus siteProjector rawLayerFactor
  simp_rw [finiteRawRecord_slotOption]

/-- Every original record prefix yields exactly the literal sequence of
physical layer operations in the complete raw instrument. -/
theorem amplitude_historyOfRaw {R : Type*} (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : Matrix R (Fin (2 * n) → Fin q) ℂ) (k : ℕ) (hk : k ≤ T) :
    amplitude ψ (rawLayerInstrument hn hT σ U) k (historyOfRaw σ r k hk) =
      literalLayerAmplitude hn hT σ r U ψ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [historyOfRaw_succ, amplitude, ih (by omega)]
    change Research.BornConservation.branch (literalLayerAmplitude hn hT σ r U ψ k)
      (rawLayerKraus hn hT σ U k ((finiteRawRecordEquiv σ).symm r ⟨k, by omega⟩)) = _
    rw [rawLayerKraus_record hn hT σ r U (⟨k, by omega⟩ : Fin T)]
    ext a z
    simp only [Research.BornConservation.branch, Matrix.mul_apply, Matrix.transpose_apply,
      literalLayerAmplitude, dif_pos (show k < T by omega)]
    rw [unitaryBlock_eq_mulVec]
    change (∑ v, literalLayerAmplitude hn hT σ r U ψ k a v *
      (Matrix.diagonal (rawLayerFactor σ r ⟨k, by omega⟩) * layerUnitary hn hT U k) z v) = _
    simp only [Matrix.diagonal_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [layerUnitary]
    ring

/-- Exact full-history/actual raw-record amplitude equality, suitable for
reindexing Born averages and applying all-prefix martingale control. -/
theorem amplitude_rawHistoryRecord {R : Type*} (hn : 0 < n) (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : Matrix R (Fin (2 * n) → Fin q) ℂ) (h : History (RawLayerLabel q σ) T) :
    amplitude ψ (rawLayerInstrument hn hT σ U) T h =
      literalLayerAmplitude hn hT σ (rawHistoryRecordEquiv σ h) U ψ T := by
  have hh : historyOfRaw σ (rawHistoryRecordEquiv σ h) T le_rfl = h := by
    unfold historyOfRaw rawHistoryRecordEquiv
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change (historyRecordEquiv (RawLayerLabel q σ) T).symm
      ((historyRecordEquiv (RawLayerLabel q σ) T) h) = h
    exact (historyRecordEquiv (RawLayerLabel q σ) T).symm_apply_apply h
  calc
    _ = amplitude ψ (rawLayerInstrument hn hT σ U) T
        (historyOfRaw σ (rawHistoryRecordEquiv σ h) T le_rfl) :=
      congrArg (amplitude ψ (rawLayerInstrument hn hT σ U) T) hh.symm
    _ = _ := amplitude_historyOfRaw hn hT σ (rawHistoryRecordEquiv σ h) U ψ T le_rfl

end Research.QuantumRawHistory
