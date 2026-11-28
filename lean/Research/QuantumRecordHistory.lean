import Research.QuantumTracePrefix

/-!
# A preselected physical encoder and its actual all-prefix recovery bounds

The dependent finite record and recursive instrument history are identified
by an explicit equivalence. Selection uses the genuine encoded-input Born
error, with the complete physical record sum retained.
-/

namespace Research.QuantumRecordHistory

open scoped BigOperators Matrix ENNReal
open Research.HaarChoiCore Research.HaarBornLaw
open Research.BornConservation Research.InstrumentTree Research.EncodedInput
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumTracePrefix

/-- Recursive physical histories and the actual dependent finite record
have exactly the same labels, in chronological order. -/
def historyRecordEquiv (A : ℕ → Type*) :
    (N : ℕ) → History A N ≃ ((i : Fin N) → A i.val)
  | 0 => show PUnit ≃ ((i : Fin 0) → A i.val) from Equiv.ofUnique _ _
  | N + 1 =>
      ((Equiv.prodCongr (historyRecordEquiv A N) (Equiv.refl (A N))).trans
        (Equiv.prodComm _ _)).trans (Fin.snocEquiv (fun i : Fin (N + 1) => A i.val))

abbrev Outcome (q : ℕ) (η : ℕ → Bool × Bool) (n : ℕ) :=
  SlotLabel q (η n).1 × SlotLabel q (η n).2

abbrev maskPrefix (η : ℕ → Bool × Bool) (N : ℕ) : Mask N := fun i => η i.val

variable {q : ℕ} {Q S R : Type*}
variable [Fintype Q] [DecidableEq Q] [DecidableEq S]

/-- Equality of the actual coefficient matrices, before any integration or
normalization. It includes all zero-probability histories. -/
theorem physicalAmplitude_historyRecord (η : ℕ → Bool × Bool)
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (ψ : Matrix R Q ℂ)
    (N : ℕ) (h : History (Outcome q η) N) :
    physicalAmplitude e U (labelArray (maskPrefix η N)
      (historyRecordEquiv (Outcome q η) N h)) ψ N =
      amplitude ψ (physicalInstrument η e U) N h := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rcases h with ⟨h, a⟩
    change physicalAmplitude e U
      (labelArray (maskPrefix η (N + 1))
        (Fin.snoc (historyRecordEquiv (Outcome q η) N h) a)) ψ (N + 1) = _
    rw [physicalAmplitude_snoc]
    change branch (physicalAmplitude e U
      (labelArray (maskPrefix η N) (historyRecordEquiv (Outcome q η) N h)) ψ N)
        (physicalKraus (e N) (U N) (localLabels (η N) a)) = _
    rw [ih]
    rfl

variable [Fintype R] [DecidableEq R]

/-- Reindexing by the explicit bijection gives the actual finite-record
Schatten-one mean used by the tree recovery theorem. -/
theorem meanTraceDeviation_eq_record_sum (η : ℕ → Bool × Bool)
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (ψ : Matrix R Q ℂ)
    (c : Mat R) (N : ℕ) :
    meanTraceDeviation ψ (physicalInstrument η e U) c N =
      ∑ r : Record q (maskPrefix η N),
        amplitudeWeight (physicalAmplitude e U (labelArray (maskPrefix η N) r) ψ N) *
        traceNorm (normalizedReference
          (physicalAmplitude e U (labelArray (maskPrefix η N) r) ψ N) - c) := by
  rw [← (historyRecordEquiv (Outcome q η) N).sum_comp]
  apply Finset.sum_congr rfl
  intro h _
  rw [physicalAmplitude_historyRecord]
  rfl

end Research.QuantumRecordHistory
