import Research.QuantumPositiveRootRegularity
import Research.QuantumRecoveryTree

/-!
# The actual diamond-error random variable and finite prefix maxima

Half the diamond norm is the supremum over every finite ancilla and every
complex input, normalized by its genuine trace norm. A proved reduction to
countably many dense matrix tests makes this exact supremum measurable.
-/

namespace Research.QuantumDiamondObservable

open scoped BigOperators Matrix ENNReal
open MeasureTheory Topology
open Research.QuantumCutCore Research.QuantumTraceNorm Research.QuantumDiamond
open Research.QuantumPolarDecoder Research.QuantumRecoveryMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The true S1 norm is continuous for arbitrary complex matrices, through
the already proved Hermitian-dilation identity. -/
theorem continuous_traceNorm : Continuous (traceNorm (n := n)) := by
  have hc : Continuous (fun X : Mat n => traceNorm (hermitianDilation X)) :=
    continuous_traceNorm_hermitian hermitianDilation
      (by unfold hermitianDilation; fun_prop) hermitianDilation_isHermitian
  have he : (fun X : Mat n => (1 / 2 : ℝ) * traceNorm (hermitianDilation X)) = traceNorm := by
    funext X
    rw [traceNorm_hermitianDilation]
    ring
  rw [← he]
  exact continuous_const.mul hc

variable {κ : Type*} [Fintype κ]

omit [DecidableEq n] in
theorem continuous_amplifiedMap (a : ℕ) :
    Continuous (fun p : (κ → Mat n) × Mat (Fin a × n) =>
      Research.QuantumChannel.amplifiedMap a p.1 p.2) := by
  unfold Research.QuantumChannel.amplifiedMap Research.QuantumChannel.krausMap
  apply continuous_finset_sum
  intro h _
  have hk : Continuous (fun p : (κ → Mat n) × Mat (Fin a × n) =>
      Research.QuantumChannel.amplifyKraus a (p.1 h)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : (κ → Mat n) × Mat (Fin a × n) =>
      (1 : Mat (Fin a)) i.1 j.1 * p.1 h i.2 j.2)
    fun_prop
  exact (hk.matrix_mul continuous_snd).matrix_mul hk.matrix_conjTranspose

noncomputable def amplificationRatio (B : κ → Mat n) (a : ℕ) (X : Mat (Fin a × n)) : ℝ :=
  traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) / (2 * traceNorm X)

/-- Exact half-diamond norm as an extended nonnegative real, before finiteness
is derived for the actual complete recovery channel. -/
noncomputable def diamondENN (B : κ → Mat n) : ℝ≥0∞ :=
  ⨆ a : ℕ, ⨆ X : Mat (Fin a × n), ENNReal.ofReal (amplificationRatio B a X)

private noncomputable def denseDiamondENN (B : κ → Mat n) : ℝ≥0∞ :=
  ⨆ a : ℕ, ⨆ k : ℕ, ENNReal.ofReal
    (amplificationRatio B a (TopologicalSpace.denseSeq (Mat (Fin a × n)) k))

theorem amplificationRatio_nonneg (B : κ → Mat n) (a : ℕ) (X : Mat (Fin a × n)) :
    0 ≤ amplificationRatio B a X :=
  div_nonneg (traceNorm_nonneg _) (mul_nonneg (by norm_num) (traceNorm_nonneg _))

theorem amplificationRatio_le_iff (B : κ → Mat n) (a : ℕ)
    (X : Mat (Fin a × n)) (c : ℝ) (hc : 0 ≤ c) :
    amplificationRatio B a X ≤ c ↔
      traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤ 2 * c * traceNorm X := by
  by_cases hX : traceNorm X = 0
  · have hz : X = 0 := (traceNorm_eq_zero_iff X).mp hX
    subst X
    simp [amplificationRatio, Research.QuantumChannel.amplifiedMap,
      Research.QuantumChannel.krausMap, hc]
  · have hp : 0 < 2 * traceNorm X := mul_pos (by norm_num)
      (lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm hX))
    rw [amplificationRatio, div_le_iff₀ hp]
    constructor <;> intro h <;> nlinarith

theorem diamondENN_le_iff_uniform (B : κ → Mat n) (c : ℝ) (hc : 0 ≤ c) :
    diamondENN B ≤ ENNReal.ofReal c ↔ ∀ (a : ℕ) (X : Mat (Fin a × n)),
      traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤ 2 * c * traceNorm X := by
  simp only [diamondENN, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hc,
    amplificationRatio_le_iff B _ _ c hc]

private theorem denseDiamondENN_le_iff_uniform (B : κ → Mat n) (c : ℝ) (hc : 0 ≤ c) :
    denseDiamondENN B ≤ ENNReal.ofReal c ↔ ∀ (a : ℕ) (X : Mat (Fin a × n)),
      traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤ 2 * c * traceNorm X := by
  constructor
  · intro hb a X
    have htest (k : ℕ) :
        traceNorm (Research.QuantumChannel.amplifiedMap a B
          (TopologicalSpace.denseSeq (Mat (Fin a × n)) k) -
          TopologicalSpace.denseSeq (Mat (Fin a × n)) k) ≤
          2 * c * traceNorm (TopologicalSpace.denseSeq (Mat (Fin a × n)) k) := by
      apply (amplificationRatio_le_iff B a _ c hc).mp
      apply (ENNReal.ofReal_le_ofReal_iff hc).mp
      exact iSup_le_iff.mp (iSup_le_iff.mp hb a) k
    have hf : Continuous (fun Y : Mat (Fin a × n) =>
        Research.QuantumChannel.amplifiedMap a B Y) := by
      unfold Research.QuantumChannel.amplifiedMap Research.QuantumChannel.krausMap
      exact continuous_finset_sum _ (fun h _ =>
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    have hclosed : IsClosed {Y : Mat (Fin a × n) |
        traceNorm (Research.QuantumChannel.amplifiedMap a B Y - Y) ≤ 2 * c * traceNorm Y} :=
      isClosed_le (continuous_traceNorm.comp' (hf.sub continuous_id))
        (continuous_const.mul continuous_traceNorm)
    have hsub : Set.range (TopologicalSpace.denseSeq (Mat (Fin a × n))) ⊆
        {Y | traceNorm (Research.QuantumChannel.amplifiedMap a B Y - Y) ≤ 2 * c * traceNorm Y} := by
      rintro _ ⟨k, rfl⟩
      exact htest k
    exact (closure_minimal hsub hclosed) ((TopologicalSpace.denseRange_denseSeq _) X)
  · intro h
    apply iSup_le
    intro a
    apply iSup_le
    intro k
    exact (ENNReal.ofReal_le_ofReal_iff hc).mpr
      ((amplificationRatio_le_iff B a _ c hc).mpr (h a _))

/-- Countable tests give the exact supremum over all complex matrices and
all finite ancillary dimensions, not an ancillary-dimension truncation. -/
theorem diamondENN_eq_dense (B : κ → Mat n) : diamondENN B = denseDiamondENN B := by
  apply le_antisymm
  · by_cases ht : denseDiamondENN B = ⊤
    · simp [ht]
    · have hb : denseDiamondENN B ≤ ENNReal.ofReal (denseDiamondENN B).toReal := by
        rw [ENNReal.ofReal_toReal ht]
      have hu := (denseDiamondENN_le_iff_uniform B _ ENNReal.toReal_nonneg).mp hb
      have h := (diamondENN_le_iff_uniform B _ ENNReal.toReal_nonneg).mpr hu
      simpa only [ENNReal.ofReal_toReal ht] using h
  · apply iSup_le
    intro a
    apply iSup_le
    intro k
    exact le_iSup_of_le a (le_iSup_of_le (TopologicalSpace.denseSeq (Mat (Fin a × n)) k) le_rfl)

theorem measurable_diamondENN : Measurable (diamondENN (κ := κ) (n := n)) := by
  change Measurable (fun B : κ → Mat n => diamondENN B)
  simp_rw [diamondENN_eq_dense]
  unfold denseDiamondENN
  apply Measurable.iSup
  intro a
  apply Measurable.iSup
  intro k
  apply Measurable.ennreal_ofReal
  unfold amplificationRatio
  apply Measurable.div _ measurable_const
  apply continuous_traceNorm.measurable.comp'
  have hpair : Continuous (fun B : κ → Mat n =>
      (B, TopologicalSpace.denseSeq (Mat (Fin a × n)) k)) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun B : κ → Mat n => Research.QuantumChannel.amplifiedMap a B
      (TopologicalSpace.denseSeq (Mat (Fin a × n)) k) -
      TopologicalSpace.denseSeq (Mat (Fin a × n)) k) :=
    ((continuous_amplifiedMap (κ := κ) (n := n) a).comp' hpair).sub continuous_const
  exact hc.measurable

noncomputable def diamondError (B : κ → Mat n) : ℝ := (diamondENN B).toReal

theorem diamondError_nonneg (B : κ → Mat n) : 0 ≤ diamondError B := ENNReal.toReal_nonneg

theorem measurable_diamondError : Measurable (diamondError (κ := κ) (n := n)) :=
  measurable_diamondENN.ennreal_toReal

theorem diamondError_le_of_uniform (B : κ → Mat n) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (a : ℕ) (X : Mat (Fin a × n)),
      traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤ 2 * c * traceNorm X) :
    diamondError B ≤ c :=
  ENNReal.toReal_le_of_le_ofReal hc ((diamondENN_le_iff_uniform B c hc).mpr h)

theorem diamondENN_ne_top_of_uniform (B : κ → Mat n) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (a : ℕ) (X : Mat (Fin a × n)),
      traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤ 2 * c * traceNorm X) :
    diamondENN B ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((diamondENN_le_iff_uniform B c hc).mpr h)

theorem diamondError_le_iff_uniform (B : κ → Mat n) (c : ℝ) (hc : 0 ≤ c)
    (hfinite : diamondENN B ≠ ⊤) :
    diamondError B ≤ c ↔ ∀ (a : ℕ) (X : Mat (Fin a × n)),
      traceNorm (Research.QuantumChannel.amplifiedMap a B X - X) ≤ 2 * c * traceNorm X := by
  change (diamondENN B).toReal ≤ c ↔ _
  have h := (ENNReal.toReal_le_toReal hfinite (ENNReal.ofReal_ne_top (r := c))).trans
    (diamondENN_le_iff_uniform B c hc)
  simpa only [ENNReal.toReal_ofReal hc] using h

section CorrectedChannel

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {d : ℕ}

theorem corrected_amplifiedMap_eq (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d)
    (a : ℕ) (X : Mat (Fin a × Fin d)) :
    Research.QuantumChannel.amplifiedMap a (correctedKraus A i₀) X =
      Research.QuantumChannel.amplifiedMap a (fun h => positiveKraus (A h)) X := by
  simp only [Research.QuantumChannel.amplifiedMap, Research.QuantumChannel.krausMap,
    Research.QuantumChannel.amplifyKraus, correctedKraus, Fintype.sum_prod_type,
    Fintype.sum_option, decoderKraus_correct, Matrix.kronecker_zero,
    Matrix.conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero, add_zero]

theorem diamondENN_corrected_eq (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    diamondENN (correctedKraus A i₀) = diamondENN (fun h => positiveKraus (A h)) := by
  unfold diamondENN amplificationRatio
  simp_rw [corrected_amplifiedMap_eq]

theorem diamondError_corrected_eq (A : κ → Matrix Q (Fin d) ℂ) (i₀ : Fin d) :
    diamondError (correctedKraus A i₀) = diamondError (fun h => positiveKraus (A h)) := by
  rw [diamondError, diamondError, diamondENN_corrected_eq]

end CorrectedChannel

end Research.QuantumDiamondObservable
