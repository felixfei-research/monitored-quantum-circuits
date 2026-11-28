import Research.QuantumRecoveryMatrix
import Research.QuantumTracePrefix
import Research.QuantumPolarDecoder
import Research.QuantumDiamond

/-!
# Positive-Gram recovery channel on every actual instrument history

The total Kraus matrix of a history is constructed by multiplying the
physical history-dependent instrument matrices with the fixed encoder.
Its completeness and its equality with the existing Bell branch amplitudes
are proved. The matrix recovery estimate then applies on the same record
space as the Schatten-one prefix theorem.
-/

namespace Research.QuantumRecoveryTree

open scoped BigOperators Matrix
open Research.BornConservation Research.InstrumentTree
open Research.QuantumCutCore Research.QuantumRecoveryMatrix Research.QuantumTracePrefix

variable {A Q : ℕ → Type*} {d : ℕ}
variable [∀ n, Fintype (A n)] [∀ n, Fintype (Q n)]

noncomputable def historyKraus (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q) :
    (n : ℕ) → History A n → Matrix (Q n) (Fin d) ℂ
  | 0, _ => E
  | n + 1, (h, a) => K n h a * historyKraus E K n h

omit [∀ n, Fintype (A n)] in
/-- The cumulative physical Kraus product produces exactly the coefficient
matrix in the previously verified Born record tree. -/
theorem amplitude_eq_bell_history (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q)
    (n : ℕ) (h : History A n) :
    amplitude (Research.EncodedInput.encodedInput E) K n h =
      branch (Research.EncodedInput.bellCoefficient d) (historyKraus E K n h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases h with ⟨h, a⟩
    rw [amplitude, ih, historyKraus]
    simp only [branch, Matrix.transpose_mul, Matrix.mul_assoc]

variable [∀ n, DecidableEq (Q n)]

/-- Local physical completeness and the encoder isometry imply completeness
of the entire history Kraus family. -/
theorem historyKraus_complete (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q)
    (hE : E.conjTranspose * E = 1) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    (∑ h : History A N, (historyKraus E K N h).conjTranspose *
      historyKraus E K N h) = 1 := by
  revert hcomplete
  induction N with
  | zero =>
    intro _
    simpa only [History, historyKraus, Fintype.sum_unique] using hE
  | succ n ih =>
    intro hcomplete
    change (∑ h : History A n × A n,
      (K n h.1 h.2 * historyKraus E K n h.1).conjTranspose *
        (K n h.1 h.2 * historyKraus E K n h.1)) = 1
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ h : History A n, (historyKraus E K n h).conjTranspose *
          (∑ a : A n, (K n h a).conjTranspose * K n h a) * historyKraus E K n h := by
        apply Finset.sum_congr rfl
        intro h _
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ h : History A n,
          (historyKraus E K n h).conjTranspose * historyKraus E K n h := by
        apply Finset.sum_congr rfl
        intro h _
        rw [hcomplete n (Nat.lt_succ_self n) h, Matrix.mul_one]
      _ = 1 := ih (fun k hk => hcomplete k (Nat.lt_trans hk (Nat.lt_succ_self n)))

noncomputable def treeInfidelity (E : Matrix (Q 0) (Fin d) ℂ)
    (K : Instrument A Q) (n : ℕ) : ℝ :=
  1 - (Research.QuantumChannel.entanglementFidelity
    (fun h : History A n => positiveKraus (historyKraus E K n h))).re

/-- The physical whole-history positive-Gram channel has infidelity at most
the actual Born-weighted reference deviation, with no abstract error bound
or separately stipulated record probabilities. -/
theorem treeInfidelity_le_meanTraceDeviation (hd : 0 < d)
    (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q)
    (hE : E.conjTranspose * E = 1) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    treeInfidelity E K N ≤
      meanTraceDeviation (Research.EncodedInput.encodedInput E) K
        ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N := by
  have h := physical_positiveKraus_infidelity_bound hd (historyKraus E K N)
    (historyKraus_complete E K hE N hcomplete)
  simpa only [treeInfidelity, meanTraceDeviation, amplitude_eq_bell_history] using h

/-- One terminal true trace deviation controls the actual Bell infidelity
at every prefix for the same encoder and physical history policy. -/
theorem all_prefix_treeInfidelity (hd : 0 < d)
    (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q)
    (hE : E.conjTranspose * E = 1) {N t : ℕ}
    (hcomplete : ∀ n, n < N → CompleteAt K n) (ht : t ≤ N) :
    treeInfidelity E K t ≤
      meanTraceDeviation (Research.EncodedInput.encodedInput E) K
        ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N := by
  have hc : ((d : ℝ)⁻¹ • (1 : Mat (Fin d))).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  exact (treeInfidelity_le_meanTraceDeviation hd E K hE t
    (fun n hn => hcomplete n (Nat.lt_of_lt_of_le hn ht))).trans
      (all_prefix_meanTraceDeviation _ K _ hc hcomplete ht)

theorem prefixMax_treeInfidelity_le (hd : 0 < d)
    (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q)
    (hE : E.conjTranspose * E = 1) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    Research.ScheduleSelection.prefixMax N (treeInfidelity E K) ≤
      meanTraceDeviation (Research.EncodedInput.encodedInput E) K
        ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N :=
  Research.ScheduleSelection.prefixMax_le_iff.mpr
    (fun _ ht => all_prefix_treeInfidelity hd E K hE hcomplete ht)

/-- Entanglement infidelity of the actual physical record instrument followed
by the explicitly constructed record-dependent CPTP decoder. -/
noncomputable def decodedTreeInfidelity (E : Matrix (Q 0) (Fin d) ℂ)
    (K : Instrument A Q) (i₀ : Fin d) (n : ℕ) : ℝ :=
  1 - (Research.QuantumChannel.entanglementFidelity
    (Research.QuantumPolarDecoder.correctedKraus (historyKraus E K n) i₀)).re

theorem decodedTreeInfidelity_eq (hd : 0 < d) (E : Matrix (Q 0) (Fin d) ℂ)
    (K : Instrument A Q) (i₀ : Fin d) (n : ℕ) :
    decodedTreeInfidelity E K i₀ n = treeInfidelity E K n := by
  rw [decodedTreeInfidelity, Research.QuantumPolarDecoder.correctedKraus_entanglementFidelity hd]
  rfl

/-- This is the actual decoder's all-prefix error bound. The decoder
construction, the positive-Kraus channel identification, the physical Born
law and the trace-norm monotonicity have all been proved. -/
theorem prefixMax_decodedTreeInfidelity_le (hd : 0 < d)
    (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q) (i₀ : Fin d)
    (hE : E.conjTranspose * E = 1) (N : ℕ)
    (hcomplete : ∀ n, n < N → CompleteAt K n) :
    Research.ScheduleSelection.prefixMax N (decodedTreeInfidelity E K i₀) ≤
      meanTraceDeviation (Research.EncodedInput.encodedInput E) K
        ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N := by
  have heq : decodedTreeInfidelity E K i₀ = treeInfidelity E K :=
    funext (decodedTreeInfidelity_eq hd E K i₀)
  rw [heq]
  exact prefixMax_treeInfidelity_le hd E K hE N hcomplete

/-- The same terminal Born mean controls the actual recovered channel at
every prefix, on every finite ancilla and every complex input matrix. -/
theorem all_prefix_decoded_diamond_bound (hd : 0 < d)
    (E : Matrix (Q 0) (Fin d) ℂ) (K : Instrument A Q) (i₀ : Fin d)
    (hE : E.conjTranspose * E = 1) {N t : ℕ}
    (hcomplete : ∀ n, n < N → CompleteAt K n) (ht : t ≤ N)
    (a : ℕ) (X : Mat (Fin a × Fin d)) :
    Research.QuantumCutCore.traceNorm
      (Research.QuantumChannel.amplifiedMap a
        (Research.QuantumPolarDecoder.correctedKraus (historyKraus E K t) i₀) X - X) ≤
      2 * (d : ℝ) *
        meanTraceDeviation (Research.EncodedInput.encodedInput E) K
          ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N *
        Research.QuantumCutCore.traceNorm X := by
  have hc : ((d : ℝ)⁻¹ • (1 : Mat (Fin d))).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have hlocal := Research.QuantumDiamond.physical_decoded_diamond_bound hd
    (historyKraus E K t) i₀
    (historyKraus_complete E K hE t
      (fun n hn => hcomplete n (Nat.lt_of_lt_of_le hn ht))) a X
  have hbound : Research.QuantumCutCore.traceNorm
      (Research.QuantumChannel.amplifiedMap a
        (Research.QuantumPolarDecoder.correctedKraus (historyKraus E K t) i₀) X - X) ≤
      2 * (d : ℝ) *
        meanTraceDeviation (Research.EncodedInput.encodedInput E) K
          ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) t *
        Research.QuantumCutCore.traceNorm X := by
    simpa only [meanTraceDeviation, amplitude_eq_bell_history] using hlocal
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (all_prefix_meanTraceDeviation _ K _ hc hcomplete ht) (by positivity))
    (Research.QuantumCutCore.traceNorm_nonneg X))

end Research.QuantumRecoveryTree
