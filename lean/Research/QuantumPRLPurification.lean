import Research.QuantumRawMixedState
import Research.QuantumTemporalSelection
import Research.QuantumEntropyHit

/-!
# Canonical exponential-horizon purification theorem

The law is the same actual original Bernoulli-mask and normalized local
Haar-gate law as in the memory theorem. The state evolves from I/q^L
under the literal complete raw layer instrument.
-/

namespace Research.QuantumPRLPurification

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.HaarChoiCore Research.InstrumentTree Research.QuantumCutCore
open Research.QuantumEncoderSelection Research.QuantumRawMeasure Research.QuantumRawInstrument
open Research.QuantumRawPurification Research.QuantumRawMixedState
open Research.QuantumMemoryRates Research.QuantumUnitaryHaar
open Research.QuantumTemporalSelection Research.QuantumEntropyHit
open Research.QuantumEncoderLaw Research.QuantumReferencePurification

local instance gateMeasurableSpace (q : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ) := borel _
local instance gateBorelSpace (q : ℕ) : BorelSpace (Matrix.unitaryGroup (Pair q) ℂ) := ⟨rfl⟩
local instance maskMeasurableSpace (n T : ℕ) : MeasurableSpace (RawMask n T) := ⊤
local instance maskMeasurableSingletonClass (n T : ℕ) :
    MeasurableSingletonClass (RawMask n T) := ⟨fun _ => trivial⟩

/-- Literal restriction of a complete chronological raw history. -/
def historyPrefix {A : ℕ → Type*} {N t : ℕ} (ht : t ≤ N) (h : History A N) : History A t :=
  (Research.QuantumRecordHistory.historyRecordEquiv A t).symm
    (fun i => Research.QuantumRecordHistory.historyRecordEquiv A N h (Fin.castLE ht i))

@[simp] theorem historyPrefix_self {A : ℕ → Type*} {N : ℕ} (h : History A N) :
    historyPrefix (le_refl N) h = h := by
  simp [historyPrefix]

theorem historyPrefix_succ {A : ℕ → Type*} {N t : ℕ} (ht : t ≤ N)
    (h : History A N) (a : A N) :
    historyPrefix (ht.trans (Nat.le_succ N)) (h, a) = historyPrefix ht h := by
  apply (Research.QuantumRecordHistory.historyRecordEquiv A t).injective
  simp only [historyPrefix, Equiv.apply_symm_apply]
  funext i
  change Fin.snoc (α := fun j : Fin (N + 1) => A j.val)
      (Research.QuantumRecordHistory.historyRecordEquiv A N h) a
      (Fin.castLE (ht.trans (Nat.le_succ N)) i) =
    Research.QuantumRecordHistory.historyRecordEquiv A N h (Fin.castLE ht i)
  change Fin.snoc (α := fun j : Fin (N + 1) => A j.val)
      (Research.QuantumRecordHistory.historyRecordEquiv A N h) a (Fin.castLE ht i).castSucc = _
  exact Fin.snoc_castSucc (α := fun j : Fin (N + 1) => A j.val) a
    (Research.QuantumRecordHistory.historyRecordEquiv A N h) (Fin.castLE ht i)

theorem entropy_threshold (L : ℕ) :
    Real.exp (-(Real.log 2 / 64 * (L : ℝ))) = (2 : ℝ) ^ (-(L : ℝ) / 64) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Canonical local Haar law and exactly H=2^floor(L/32), with no auxiliary
probability-law, projection, dimension-choice or horizon premise. -/
theorem canonical_mixed_largest_horizon {n q : ℕ} {p : ℝ}
    (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (hL : 128 ≤ 2 * n) :
    (∫ x, rawMixedHitProbability (by omega : 0 < n) (horizon_pos (2 * n)) x
      ((2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64)) (horizon (2 * n))
        ∂circuitLaw n (horizon (2 * n)) q p) ≤
      3 * (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64) := by
  have hT : 2 ≤ horizon (2 * n) := (by norm_num : 2 ≤ 16).trans (horizon_ge_sixteen hL)
  simpa only [circuitLaw, purificationRate] using
    literal_mixed_slow_purification (normalizedHaar (A := Pair q)) hL hT le_rfl hq hp0 hp1

/-- The recursive event is exactly an existential quantifier over all
chronological prefixes, including the initial state at t=0. -/
theorem hasEntropyHit_iff_exists_prefix {A : ℕ → Type*}
    (x : (t : ℕ) → History A t → ℝ) (c : ℝ) (N : ℕ) (h : History A N) :
    hasEntropyHit x c N h ↔
      ∃ t : ℕ, ∃ ht : t ≤ N, -Real.log (x t (historyPrefix ht h)) < c := by
  induction N with
  | zero =>
    constructor
    · intro hh
      exact ⟨0, le_rfl, by simpa only [historyPrefix_self] using hh⟩
    · rintro ⟨t, ht, hh⟩
      have he : t = 0 := by omega
      subst t
      simpa only [historyPrefix_self] using hh
  | succ N ih =>
    rcases h with ⟨h, a⟩
    change (hasEntropyHit x c N h ∨ -Real.log (x (N + 1) (h, a)) < c) ↔ _
    constructor
    · rintro (hh | hh)
      · obtain ⟨t, ht, he⟩ := (ih h).mp hh
        refine ⟨t, ht.trans (Nat.le_succ N), ?_⟩
        exact (congrArg (fun z : History A t => -Real.log (x t z) < c)
          (historyPrefix_succ ht h a)).mpr he
      · exact ⟨N + 1, le_rfl, by simpa only [historyPrefix_self] using hh⟩
    · rintro ⟨t, ht, hh⟩
      by_cases he : t = N + 1
      · subst t
        exact Or.inr (by simpa only [historyPrefix_self] using hh)
      · apply Or.inl
        apply (ih h).mpr
        have ht' : t ≤ N := by omega
        refine ⟨t, ht', ?_⟩
        have hr : historyPrefix ht (h, a) = historyPrefix ht' h := historyPrefix_succ ht' h a
        exact (congrArg (fun z : History A t => -Real.log (x t z) < c) hr).mp hh

variable {n T q : ℕ}

/-- Literal probability over all original terminal records of a strict
min-entropy failure at some observed physical prefix. The density matrix
and its Born weight are computed by the independent mixed-state recursion. -/
noncomputable def mixedEntropyFailure (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (c : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ h : History (RawLayerLabel q x.1) N,
    if ∃ t : ℕ, ∃ ht : t ≤ N,
      -Real.log (rawMixedLargest hn hT x t (historyPrefix ht h)) < c
    then rawMixedBornWeight hn hT x N h else 0

theorem mixedEntropyFailure_eq (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (c : ℝ) (N : ℕ) :
    mixedEntropyFailure hn hT x c N =
      entropyHitProbability bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) c N := by
  classical
  have hx : rawMixedLargest hn hT x =
      referenceTrajectoryLargest bellOn (rawLayerInstrument.{0} hn hT x.1 x.2) := by
    funext t h
    exact rawMixedLargest_eq hn hT x t h
  unfold mixedEntropyFailure entropyHitProbability
  apply Finset.sum_congr rfl
  intro h _
  simp only [rawMixedBornWeight_eq, hx, ← hasEntropyHit_iff_exists_prefix]

theorem mixedEntropyFailure_nonneg (hn : 0 < n) (hT : 0 < T)
    (x : RawSchedule n T q) (c : ℝ) (N : ℕ) : 0 ≤ mixedEntropyFailure hn hT x c N := by
  rw [mixedEntropyFailure_eq]
  exact entropyHitProbability_nonneg _ _ _ _

theorem mixedEntropyFailure_le_one (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (x : RawSchedule n T q) (c : ℝ) (N : ℕ) : mixedEntropyFailure hn hT x c N ≤ 1 := by
  rw [mixedEntropyFailure_eq]
  have hQ : 0 < Fintype.card (PhysicalBasis n q) := by
    simp only [PhysicalBasis, Fintype.card_fun, Fintype.card_fin]
    exact pow_pos hq _
  exact (entropyHitProbability_le_mass _ _ c N
    (fun k _ => rawLayerInstrument_complete hn hT x.1 x.2 k)).trans_eq (bellOn_bornWeight hQ)

theorem measurable_mixedEntropyFailure (hn : 0 < n) (hT : 0 < T) (c : ℝ) (N : ℕ) :
    Measurable (fun x : RawSchedule n T q => mixedEntropyFailure hn hT x c N) := by
  simp_rw [mixedEntropyFailure_eq]
  apply measurable_from_prod_countable_right
  intro σ
  exact measurable_entropyHitProbability
    (A := RawLayerLabel q σ) (S := fun _ => PhysicalBasis n q)
    (fun _ : RawGates n T q => bellOn)
    (fun U => rawLayerInstrument.{0} hn hT σ U) measurable_const
    (fun k h a => measurable_rawLayerInstrument hn hT σ k h a) c N

theorem integrable_mixedEntropyFailure (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℝ) (N : ℕ) :
    Integrable (fun x => mixedEntropyFailure hn hT x c N) (circuitLaw n T q p) := by
  letI : IsProbabilityMeasure (circuitLaw n T q p) :=
    rawScheduleLaw_probability (normalizedHaar (A := Pair q)) hp0 hp1
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_mixedEntropyFailure hn hT c N).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (mixedEntropyFailure_nonneg hn hT x c N)]
  exact mixedEntropyFailure_le_one hn hT hq x c N

/-- The manuscript's original strict min-entropy event at the exact
exponential horizon, under canonical local Haar gates and the original
Bernoulli masks and full Born records. Impossible histories contribute
zero, including histories with a zero-probability earlier prefix. -/
theorem literal_mixed_entropy_horizon {p : ℝ}
    (hq : 256 ≤ q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64) (hL : 128 ≤ 2 * n) :
    (∫ x, mixedEntropyFailure (by omega : 0 < n) (horizon_pos (2 * n)) x
      (Real.log 2 / 64 * ((2 * n : ℕ) : ℝ)) (horizon (2 * n))
        ∂circuitLaw n (horizon (2 * n)) q p) ≤
      3 * (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64) := by
  letI : IsProbabilityMeasure (circuitLaw n (horizon (2 * n)) q p) :=
    rawScheduleLaw_probability (normalizedHaar (A := Pair q)) hp0 (by linarith : p ≤ 1)
  have hQ : 0 < Fintype.card (PhysicalBasis n q) := by
    simp only [PhysicalBasis, Fintype.card_fun, Fintype.card_fin]
    exact pow_pos (by omega : 0 < q) _
  have hE := integrable_mixedEntropyFailure (by omega : 0 < n) (horizon_pos (2 * n))
    (by omega : 0 < q) hp0 (by linarith : p ≤ 1)
    (Real.log 2 / 64 * ((2 * n : ℕ) : ℝ)) (horizon (2 * n))
  have hM := integrable_rawHitProbability (circuitLaw n (horizon (2 * n)) q p)
    (by omega : 0 < n) (horizon_pos (2 * n)) (by omega : 0 < q)
    ((2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64)) (horizon (2 * n))
  have hM' : Integrable (fun x => rawMixedHitProbability (by omega : 0 < n) (horizon_pos (2 * n)) x
      ((2 : ℝ) ^ (-((2 * n : ℕ) : ℝ) / 64)) (horizon (2 * n)))
      (circuitLaw n (horizon (2 * n)) q p) := by
    simpa only [rawMixedHitProbability_eq] using hM
  apply (integral_mono hE hM' ?_).trans (canonical_mixed_largest_horizon hq hp0 hp1 hL)
  intro x
  dsimp only
  rw [mixedEntropyFailure_eq, rawMixedHitProbability_eq]
  have h := entropyHitProbability_le_referenceHitProbability hQ bellOn
    (rawLayerInstrument.{0} (by omega : 0 < n) (horizon_pos (2 * n)) x.1 x.2)
    (Real.log 2 / 64 * ((2 * n : ℕ) : ℝ)) (horizon (2 * n))
    (fun k _ => rawLayerInstrument_complete (by omega) (horizon_pos (2 * n)) x.1 x.2 k)
  simpa only [entropy_threshold, rawHitProbability] using h

end Research.QuantumPRLPurification
