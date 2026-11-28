import Research.QuantumSpatialChronology
import Research.QuantumSpatialDecoupling
import Research.QuantumSpectralBorn
import Research.QuantumGraphRecords

/-!
# Exact physical half-chain compression and baseline normalization

The actual spatial graph matrix is the unnormalized physical half-chain
marginal, with its derived q^k scalar. The exact uniform effective-label
weight cancels that scalar before the original mask average is taken.
-/

namespace Research.QuantumSpatialBorn

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTraceNorm
open Research.QuantumVertexRegister (GateIndex)
open Research.QuantumCylinderNetwork Research.QuantumInstrumentTransfer Research.QuantumSpectralBorn
open Research.BrickworkMasks Research.BrickworkGeometry Research.BrickworkRecords
open Research.BrickworkWireEquiv Research.QuantumBrickworkChronology Research.QuantumGraphRecords
open Research.QuantumSpatialCoordinates Research.QuantumSpatialChronology Research.QuantumSpatialDecoupling
open Research.TemporalCore Research.Constants

variable {n T q : ℕ}

theorem half_register_dimension (hn : 2 ≤ n) (hq : 256 ≤ q) :
    2 ≤ Fintype.card (Fin n → Fin q) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact (by omega : 2 ≤ q).trans (Nat.le_self_pow (by omega : n ≠ 0) q)

/-- The auxiliary reference is a fixed pure ket; the actual chain input
is exactly the tensor product of the specified local vectors. -/
theorem initialAmplitude_eq_product_input (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (a z : Fin (2 * n) → Fin q) :
    initialAmplitude hq α a z =
      if a = (fun _ => ⟨0, hq⟩) then ∏ i, α i (z i) else 0 := by
  classical
  by_cases ha : a = (fun _ => ⟨0, hq⟩)
  · subst a
    simp [initialAmplitude, Research.QuantumSpatialResource.initialCoefficient]
  · rw [if_neg ha]
    unfold initialAmplitude
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ ⟨0, hq⟩ := by
      by_contra h
      apply ha
      funext i
      exact not_ne_iff.mp (not_exists.mp h i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp only [Research.QuantumSpatialResource.initialCoefficient, if_neg hi])

/-- A concrete complement-coordinate change and scalar amplitude change
produce precisely the physical marginal scalar, not a conditional state. -/
theorem reindexed_gram {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (e : B ≃ R) (C : Matrix R A ℂ) (c : ℂ) :
    (show Matrix A B ℂ from fun a b => c * C (e b) a) *
      Matrix.conjTranspose (fun a b => c * C (e b) a) =
      Complex.normSq c • physicalMarginal C := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    physicalMarginal, Matrix.transpose_apply, Complex.real_smul]
  rw [← e.sum_comp (fun r => star (C r a') * C r a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [star_mul]
  calc
    _ = (c * star c) * (star (C (e b) a') * C (e b) a) := by ring
    _ = _ := by rw [Complex.star_def, Complex.mul_conj]

noncomputable def physicalCutCoefficient (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    Matrix ((Fin (2 * n) → Fin q) × (Fin n → Fin q)) (Fin n → Fin q) ℂ :=
  cutCoefficients outputCut (physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
    (circuitLabels hn hT labels) (initialAmplitude hq α) (Fintype.card (GateIndex n T)))

/-- The actual graph contraction on the left output half is exactly the
same physical trajectory's unnormalized reduced state, with the derived
Haar--Choi record factor. -/
theorem spatial_contraction_eq_physical_marginal (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    contractionMultilinear (graphCoefficient hT hq α labels) (fun g => choiEffect (U g).val) =
      (q : ℝ) ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) •
        physicalMarginal (physicalCutCoefficient hn hT hq α labels U) := by
  classical
  rw [physical_contraction_eq_gram hq]
  have he : physicalCoefficient (graphCoefficient hT hq α labels) U =
      fun a b => rootDim q ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) *
        physicalCutCoefficient hn hT hq α labels U (traceBoundaryEquiv b) a := by
    funext a b
    exact Research.QuantumSpatialChronology.physicalCoefficient_eq_physicalAmplitude
      hn hT hq α labels U a b
  rw [he, reindexed_gram, map_pow, rootDim_normSq]

noncomputable def measuredCount (hT : 0 < T) (η : Opportunity (2 * n) T → Bool) : ℕ :=
  Fintype.card (EffectiveMeasured hT η)

theorem effective_recordCount (hn : 0 < n) (hT : 0 < T)
    (η : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT η) :
    recordCount (circuitLabels hn hT (effectiveLabels hT η r)) (Fintype.card (GateIndex n T)) =
      measuredCount hT η := by
  classical
  rw [← measured_edges_eq_recordCount hn hT (effectiveLabels hT η r)
    (fun i => effectiveLabels_reference hT η r i)]
  unfold measuredCount EffectiveMeasured
  rw [Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  unfold effectiveLabels
  split_ifs <;> rfl

theorem effectiveRecord_card_eq_power (hT : 0 < T) (η : Opportunity (2 * n) T → Bool) :
    Fintype.card (EffectiveRecord q hT η) = q ^ measuredCount hT η := by
  simp [EffectiveRecord, measuredCount]

variable {D : Type} [Fintype D] [DecidableEq D]

noncomputable def physicalError (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ) : ℝ :=
  traceNorm (Research.HaarCompression.haarCompression P
    (physicalMarginal (physicalCutCoefficient hn hT hq α labels z.1)) z.2)

theorem spatialError_eq_physicalError (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    spatialError hT hq α labels P z =
      (q : ℝ) ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) *
        physicalError hn hT hq α labels P z := by
  unfold spatialError spatialMatrix
  rw [spatial_contraction_eq_physical_marginal hn hT hq]
  have hl := ((compressionLinear P z.2).restrictScalars ℝ).map_smul
    ((q : ℝ) ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)))
    (physicalMarginal (physicalCutCoefficient hn hT hq α labels z.1))
  change Research.HaarCompression.haarCompression P
      ((q : ℝ) ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) •
        physicalMarginal (physicalCutCoefficient hn hT hq α labels z.1)) z.2 =
    (q : ℝ) ^ recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) •
      Research.HaarCompression.haarCompression P
        (physicalMarginal (physicalCutCoefficient hn hT hq α labels z.1)) z.2 at hl
  rw [hl, traceNorm_real_smul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  rfl

/-- Exact pointwise cancellation of the graph's normalization by the
actual effective record-space cardinality. -/
theorem effective_spatialError_eq (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (η : Opportunity (2 * n) T → Bool) (r : EffectiveRecord q hT η)
    (P : Matrix D (Fin n → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    (Fintype.card (EffectiveRecord q hT η) : ℝ)⁻¹ *
      spatialError hT hq α (effectiveLabels hT η r) P z =
        physicalError hn hT hq α (effectiveLabels hT η r) P z := by
  rw [spatialError_eq_physicalError hn, effective_recordCount, effectiveRecord_card_eq_power,
    Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hq))), one_mul]

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

omit [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
  [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
/-- The auxiliary label average is exactly the sum of physical
unnormalized errors, before any use of the spectral transfer theorem. -/
theorem recordMean_eq_physical_sum (hn : 0 < n) (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool)
    (P : Matrix D (Fin n → Fin q) ℂ) :
    recordMean μ ν hT hq α η P =
      ∑ r : EffectiveRecord q hT η, ∫ z,
        physicalError hn hT hq α (effectiveLabels hT η r) P z
          ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
  unfold recordMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => effective_spatialError_eq hn hT hq α η r P z)

/-- Source-constant physical half-chain compression error bound on the
actual effective trajectories, averaged over the original raw masks.
The sum uses physical squared amplitudes through homogeneous error, with
no auxiliary label weight remaining. -/
theorem actual_physical_spatial_error_bound (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      ∑ r : EffectiveRecord q (by omega : 0 < T) η, ∫ z,
        physicalError (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q)
          α (effectiveLabels (by omega : 0 < T) η r) P z
          ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      K q p * Real.sqrt (Fintype.card D) * theta q p ^ n := by
  simp_rw [← recordMean_eq_physical_sum μ ν]
  exact raw_mask_spatial_decoupling μ ν hn hT hq hp0 hp1 α hα (half_register_dimension hn hq) hD hDA P hP

end Research.QuantumSpatialBorn
