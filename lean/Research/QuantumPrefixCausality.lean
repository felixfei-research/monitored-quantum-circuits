import Research.QuantumRawHistory
import Research.QuantumRecoveryTree

/-!
# Causality of the actual raw circuit and its polar decoder

Equality of the physical gates and measured labels strictly before a
physical layer boundary implies equality of its Kraus operator, for any
future gates, locations and records. The resulting equality is transported
to the very history Kraus operators and polar decoder used by the memory
theorem. No prefix Kraus equality is assumed.
-/

namespace Research.QuantumPrefixCausality

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumBrickworkChronology
open Research.BrickworkSchedule Research.BrickworkPrefixSchedule
open Research.QuantumRawLayerEvolution Research.QuantumRawInstrument Research.QuantumRawHistory
open Research.QuantumRecoveryTree Research.QuantumPolarDecoder Research.QuantumCutCore
open Research.InstrumentTree Research.QuantumRecordHistory Research.HaarBornLaw

section Block

variable {q : ℕ} {Q S : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq S]

private theorem unitaryBlockMatrix_congr (e : ℕ → Q ≃ Pair q × S)
    (U V : ℕ → Gate q) (start k : ℕ)
    (hUV : ∀ j, start ≤ j → j < start + k → U j = V j) :
    unitaryBlockMatrix e U start k = unitaryBlockMatrix e V start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unitaryBlockMatrix, unitaryBlockMatrix,
      hUV (start + k) (by omega) (by omega), ih (fun j hlo hhi => hUV j hlo (by omega))]

end Block

variable {n T q d : ℕ}

/-- The actual gate at a rank in a layer's proved interval belongs to
that physical layer; an arbitrary rank-order approximation is not used. -/
theorem gateAt_time_in_layer (hn : 0 < n) (hT : 0 < T) (s j : ℕ)
    (hlo : gateCountBefore n T s ≤ j)
    (hhi : j < gateCountBefore n T (s + 1)) : (gateAt hn hT j).val.1.val = s := by
  have hj : j < Fintype.card (GateIndex n T) := hhi.trans_le (gateCountBefore_le_card _)
  apply (rank_mem_layer_iff (gateAt hn hT j) s).mp
  rw [gateAt_index hn hT j hj]
  exact ⟨hlo, hhi⟩

/-- A physical layer's unitary depends only on its actual matching gates. -/
theorem layerUnitary_congr (hn : 0 < n) (hT : 0 < T)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (s : ℕ)
    (hUV : ∀ g, g.val.1.val = s → U g = V g) :
    layerUnitary hn hT U s = layerUnitary hn hT V s := by
  unfold layerUnitary
  apply unitaryBlockMatrix_congr
  intro j hlo hhi
  have hc := gateCountBefore_mono (n := n) (T := T) (Nat.le_succ s)
  have hj : j < gateCountBefore n T (s + 1) := by omega
  unfold circuitGates
  rw [hUV _ (gateAt_time_in_layer hn hT s j hlo hj)]

/-- Equal original masks and outcomes up to the requested physical layer
are expressed by equality of their actual site-time option labels. -/
theorem rawLayerFactor_congr
    (σ τ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (s : RawRecord q τ)
    (t : Fin T)
    (hrs : ∀ i, rawOpportunityLabels σ r (t, i) = rawOpportunityLabels τ s (t, i)) :
    rawLayerFactor σ r t = rawLayerFactor τ s t := by
  funext z
  unfold rawLayerFactor
  apply Finset.prod_congr rfl
  intro i _
  rw [hrs i]

/-- Causal equality is derived from physical gate and original label
agreement. Future gates, future measurement locations and future outcome
values can be arbitrary and need not agree. -/
theorem literalCircuitKraus_prefix_congr (hn : 0 < n) (hT : 0 < T)
    (σ τ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (s : RawRecord q τ)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (ht : t ≤ T)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hrs : ∀ o, o.1.val < t → rawOpportunityLabels σ r o = rawOpportunityLabels τ s o) :
    literalCircuitKraus hn hT σ r U t = literalCircuitKraus hn hT τ s V t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htT : t < T := by omega
    have hK := ih (by omega) (fun g hg => hUV g (by omega))
      (fun o ho => hrs o (by omega))
    have hU := layerUnitary_congr hn hT U V t (fun g hg => hUV g (by omega))
    have hP := rawLayerFactor_congr σ τ r s (⟨t, htT⟩ : Fin T)
      (fun i => hrs (⟨t, htT⟩, i) (by simp))
    simp only [literalCircuitKraus, dif_pos htT]
    rw [hK, hU, hP]

/-- The causal equality holds before normalization, for every input and
untouched reference, including zero-probability records. -/
theorem literalLayerAmplitude_prefix_congr {R : Type*} (hn : 0 < n) (hT : 0 < T)
    (σ τ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (s : RawRecord q τ)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (ψ : R → (Fin (2 * n) → Fin q) → ℂ) (t : ℕ) (ht : t ≤ T)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hrs : ∀ o, o.1.val < t → rawOpportunityLabels σ r o = rawOpportunityLabels τ s o) :
    literalLayerAmplitude hn hT σ r U ψ t = literalLayerAmplitude hn hT τ s V ψ t := by
  funext a
  rw [literalLayerAmplitude_eq_Kraus, literalLayerAmplitude_eq_Kraus,
    literalCircuitKraus_prefix_congr hn hT σ τ r s U V t ht hUV hrs]

/-- The memory theorem's exact cumulative history Kraus operator is the
literal original physical prefix followed by its fixed encoder. -/
theorem historyKraus_eq_literal (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (Fin (2 * n) → Fin q) (Fin d) ℂ)
    (σ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) (t : ℕ) (ht : t ≤ T) :
    historyKraus E (rawLayerInstrument hn hT σ U) t (historyOfRaw σ r t ht) =
      literalCircuitKraus hn hT σ r U t * E := by
  induction t with
  | zero => simp only [historyKraus, literalCircuitKraus, Matrix.one_mul]
  | succ t ih =>
    rw [historyOfRaw_succ, historyKraus, ih (by omega)]
    change rawLayerKraus hn hT σ U t ((finiteRawRecordEquiv σ).symm r ⟨t, by omega⟩) *
      (literalCircuitKraus hn hT σ r U t * E) = _
    rw [rawLayerKraus_record hn hT σ r U (⟨t, by omega⟩ : Fin T)]
    simp only [literalCircuitKraus, dif_pos (show t < T by omega), Matrix.mul_assoc]

/-- Cross-schedule equality for the exact history Kraus used in recovery,
proved from identical observed physical prefixes and the same encoder. -/
theorem historyKraus_prefix_congr (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (Fin (2 * n) → Fin q) (Fin d) ℂ)
    (σ τ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (s : RawRecord q τ)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (ht : t ≤ T)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hrs : ∀ o, o.1.val < t → rawOpportunityLabels σ r o = rawOpportunityLabels τ s o) :
    historyKraus E (rawLayerInstrument hn hT σ U) t (historyOfRaw σ r t ht) =
      historyKraus E (rawLayerInstrument hn hT τ V) t (historyOfRaw τ s t ht) := by
  rw [historyKraus_eq_literal, historyKraus_eq_literal,
    literalCircuitKraus_prefix_congr hn hT σ τ r s U V t ht hUV hrs]

/-- Every actual polar-decoder Kraus operator agrees when the observed
prefix agrees. This includes the rank-deficient reset part of the decoder. -/
theorem decoderKraus_prefix_congr (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (Fin (2 * n) → Fin q) (Fin d) ℂ) (i₀ : Fin d)
    (σ τ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (s : RawRecord q τ)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (ht : t ≤ T)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hrs : ∀ o, o.1.val < t → rawOpportunityLabels σ r o = rawOpportunityLabels τ s o) :
    decoderKraus (historyKraus E (rawLayerInstrument hn hT σ U) t (historyOfRaw σ r t ht)) i₀ =
      decoderKraus (historyKraus E (rawLayerInstrument hn hT τ V) t (historyOfRaw τ s t ht)) i₀ := by
  rw [historyKraus_prefix_congr hn hT E σ τ r s U V t ht hUV hrs]

/-- The entire record-dependent CPTP decoder in the memory theorem is
causal: identical actual prefixes give the identical map on every input. -/
theorem decoderMap_prefix_congr (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (Fin (2 * n) → Fin q) (Fin d) ℂ) (i₀ : Fin d)
    (σ τ : Opportunity (2 * n) T → Bool) (r : RawRecord q σ) (s : RawRecord q τ)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (ht : t ≤ T)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hrs : ∀ o, o.1.val < t → rawOpportunityLabels σ r o = rawOpportunityLabels τ s o) :
    decoderMap (historyKraus E (rawLayerInstrument hn hT σ U) t (historyOfRaw σ r t ht)) i₀ =
      decoderMap (historyKraus E (rawLayerInstrument hn hT τ V) t (historyOfRaw τ s t ht)) i₀ := by
  rw [historyKraus_prefix_congr hn hT E σ τ r s U V t ht hUV hrs]

/-- Exactly the measured/unmeasured physical-site labels observed in a
finite recursive history. This contains no future record entries. -/
def historyLabels (σ : Opportunity (2 * n) T → Bool) (t : ℕ)
    (h : History (RawLayerLabel q σ) t) (j : Fin t) (i : Fin (2 * n)) : Option (Fin q) :=
  slotOption (rawMaskAt σ j.val i) ((historyRecordEquiv (RawLayerLabel q σ) t) h j i)

theorem historyLabels_snoc_castSucc (σ : Opportunity (2 * n) T → Bool) (t : ℕ)
    (h : History (RawLayerLabel q σ) t) (a : RawLayerLabel q σ t)
    (j : Fin t) (i : Fin (2 * n)) :
    historyLabels σ (t + 1) (h, a) j.castSucc i = historyLabels σ t h j i := by
  change slotOption (rawMaskAt σ j.val i)
    (Fin.snoc (α := fun j : Fin (t + 1) => RawLayerLabel q σ j.val)
      ((historyRecordEquiv (RawLayerLabel q σ) t) h) a j.castSucc i) = _
  rw [Fin.snoc_castSucc]
  rfl

theorem historyLabels_snoc_last (σ : Opportunity (2 * n) T → Bool) (t : ℕ)
    (h : History (RawLayerLabel q σ) t) (a : RawLayerLabel q σ t) (i : Fin (2 * n)) :
    historyLabels σ (t + 1) (h, a) (Fin.last t) i = slotOption (rawMaskAt σ t i) (a i) := by
  change slotOption (rawMaskAt σ t i)
    (Fin.snoc (α := fun j : Fin (t + 1) => RawLayerLabel q σ j.val)
      ((historyRecordEquiv (RawLayerLabel q σ) t) h) a (Fin.last t) i) = _
  rw [Fin.snoc_last]

/-- Causality directly on arbitrary observed histories, without choosing
or supplying any extension to a future full measurement record. -/
theorem observed_historyKraus_prefix_congr (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (Fin (2 * n) → Fin q) (Fin d) ℂ)
    (σ τ : Opportunity (2 * n) T → Bool)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (ht : t ≤ T)
    (h : History (RawLayerLabel q σ) t) (k : History (RawLayerLabel q τ) t)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hhk : ∀ j i, historyLabels σ t h j i = historyLabels τ t k j i) :
    historyKraus E (rawLayerInstrument hn hT σ U) t h =
      historyKraus E (rawLayerInstrument hn hT τ V) t k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases h with ⟨h, a⟩
    rcases k with ⟨k, b⟩
    have hpre := ih (by omega) h k (fun g hg => hUV g (by omega))
      (fun j i => by
        simpa only [historyLabels_snoc_castSucc] using hhk j.castSucc i)
    have hlast (i : Fin (2 * n)) :
        slotOption (rawMaskAt σ t i) (a i) = slotOption (rawMaskAt τ t i) (b i) := by
      simpa only [historyLabels_snoc_last] using hhk (Fin.last t) i
    have hP : siteProjector (rawMaskAt σ t) a = siteProjector (rawMaskAt τ t) b := by
      unfold siteProjector
      congr 1
      funext z
      apply Finset.prod_congr rfl
      intro i _
      rw [hlast i]
    have hU := layerUnitary_congr hn hT U V t (fun g hg => hUV g (by omega))
    change rawLayerKraus hn hT σ U t a * historyKraus E (rawLayerInstrument hn hT σ U) t h =
      rawLayerKraus hn hT τ V t b * historyKraus E (rawLayerInstrument hn hT τ V) t k
    rw [hpre, rawLayerKraus, rawLayerKraus, hP, hU]

/-- Prefix-causal equality of the exact branchwise polar decoder on
arbitrary observed histories, with no future records in the statement. -/
theorem observed_decoderMap_prefix_congr (hn : 0 < n) (hT : 0 < T)
    (E : Matrix (Fin (2 * n) → Fin q) (Fin d) ℂ) (i₀ : Fin d)
    (σ τ : Opportunity (2 * n) T → Bool)
    (U V : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (t : ℕ) (ht : t ≤ T)
    (h : History (RawLayerLabel q σ) t) (k : History (RawLayerLabel q τ) t)
    (hUV : ∀ g, g.val.1.val < t → U g = V g)
    (hhk : ∀ j i, historyLabels σ t h j i = historyLabels τ t k j i) :
    decoderMap (historyKraus E (rawLayerInstrument hn hT σ U) t h) i₀ =
      decoderMap (historyKraus E (rawLayerInstrument hn hT τ V) t k) i₀ := by
  rw [observed_historyKraus_prefix_congr hn hT E σ τ U V t ht h k hUV hhk]

end Research.QuantumPrefixCausality
