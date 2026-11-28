import Research.QuantumSpatialExpansion

/-!
# Global spatial decoupling for the actual product-input graph

The exact disjoint spatial wall expansion is bounded on the original Haar
gate variables. Its actual outgoing measurement labels are averaged with
their exact finite baseline weight, and the original site-time masks are
then summed using the proved ownership-fiber law.
-/

namespace Research.QuantumSpatialDecoupling

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTraceNorm
open Research.QuantumVertexRegister (GateIndex)
open Research.QuantumGraphResource Research.QuantumGateMeasure
open Research.QuantumCylinderNetwork Research.QuantumPartitionContraction
open Research.QuantumSpatialCut Research.QuantumSpatialResource
open Research.QuantumSpatialCoordinates Research.QuantumSpatialNetwork
open Research.QuantumSpatialExpansion Research.QuantumSpatialBudget
open Research.BrickworkGeometry Research.BrickworkFaces Research.BrickworkCochain
open Research.BrickworkSpatialCylinders Research.BrickworkMasks Research.BrickworkGraphMask
open Research.BrickworkRecords Research.TemporalCore Research.Constants

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ} {D : Type} [Fintype D] [DecidableEq D]

noncomputable def wallWeight (q : ℕ)
    (labels : RealEdge (2 * n) T → Option (Fin q)) (W : Finset (Edge (2 * n) T)) : ℝ :=
  gamma q ^ markedCount n T W *
    survivalFactor (1 / Real.sqrt q) (fun e => (labels e).isSome) (spatialCrossings W)

theorem wallWeight_nonneg (hq : 256 ≤ q)
    (labels : RealEdge (2 * n) T → Option (Fin q)) (W : Finset (Edge (2 * n) T)) :
    0 ≤ wallWeight q labels W := by
  apply mul_nonneg
  · exact pow_nonneg (gamma_pos_and_le (by exact_mod_cast hq)).1.le _
  · apply Finset.prod_nonneg
    intro e _
    split_ifs <;> positivity

noncomputable def spatialMatrix (hT : 0 < T) (hq0 : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ) : Mat D :=
  Research.HaarCompression.haarCompression P
    (contractionMultilinear (graphCoefficient hT hq0 α labels)
      (fun g => choiEffect (z.1 g).val)) z.2

noncomputable def spatialError (hT : 0 < T) (hq0 : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ) : ℝ :=
  traceNorm (spatialMatrix hT hq0 α labels P z)

theorem spatialMatrix_isHermitian (hT : 0 < T) (hq0 : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    (spatialMatrix hT hq0 α labels P z).IsHermitian :=
  Research.HaarCompression.haarCompression_isHermitian P _
    (contraction_isHermitian _ _ (fun g => (choiEffect_posSemidef (z.1 g).val).isHermitian)) z.2

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
local instance gateUnitarySecondCountable :
    SecondCountableTopology (Matrix.unitaryGroup (Pair q) ℂ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

theorem wall_norm_measurable (hT : 0 < T) (hq0 : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (W : Finset (Edge (2 * n) T)) :
    Measurable (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ =>
      traceNorm (compressedWallTerm hT hq0 α labels P z.1 z.2 W)) :=
  (continuous_traceNorm_hermitian _ (compressedWallTerm_continuous hT hq0 α labels P W)
    (fun z => compressedWallTerm_isHermitian hT hq0 α labels P z.1 z.2 W)).measurable

set_option maxHeartbeats 1200000 in
/-- Every canonical spatial wall supplies its own genuine protected cut;
no cut, sign, factorization or marked-gate premise is supplied externally. -/
theorem wall_lintegral_bound (hT : 0 < T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1)
    (W : Finset (Edge (2 * n) T)) (hW : W ∈ anchoredWalls n T) :
    (∫⁻ z, ENNReal.ofReal (traceNorm (compressedWallTerm hT (by omega : 0 < q)
      α labels P z.1 z.2 W)) ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) * wallWeight q labels W) := by
  classical
  let θ := canonicalSpatialSpin n T W
  let S := fun e => e ∈ spatialCrossings W
  let M := markedGates θ W
  let N := retainedGates θ W
  have hMN : ∀ g, M g → N g := marked_subset_retained θ W
  have hc := original_network_multinorm hT (by omega : 0 < q) α hα S M N hMN
    (spatialOrientation (spatialSpin θ))
    (spatial_wall_cut_incidence hT θ W (canonicalSpatialSpin_spec hW).1) labels
    (fun _ he => (Finset.mem_filter.mp he).2)
    (spatialOrientation_reference_false θ) μ ν (by omega : 2 ≤ q) hA hD hDA P hP
  have he : (∫⁻ z, ENNReal.ofReal (traceNorm (compressedWallTerm hT (by omega : 0 < q)
      α labels P z.1 z.2 W)) ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) =
      ∫⁻ z, ENNReal.ofReal (traceNorm (Research.HaarCompression.haarCompression P
        (contractionMultilinear (graphCoefficient hT (by omega : 0 < q) α labels)
          (physicalPartitionEffect M N z.1)) z.2))
          ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
    apply lintegral_congr
    intro z
    rw [compressedWallTerm_eq_partition]
  rw [he]
  convert hc using 1
  congr 2
  have hfi : (Subtype.fintype S) = (Finset.Subtype.fintype (spatialCrossings W)) :=
    Subsingleton.elim _ _
  dsimp only [S, M, θ] at hfi ⊢
  rw [hfi]
  exact (wall_norm_coefficient W labels (by exact_mod_cast hq)).symm

/-- The original graph's full Haar average is bounded by the actual
single-wall sum, after exact free-spin recombination. -/
theorem global_lintegral_bound (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫⁻ z, ENNReal.ofReal (spatialError (by omega : 0 < T) (by omega : 0 < q) α labels P z)
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) * ∑ W ∈ anchoredWalls n T, wallWeight q labels W) := by
  classical
  have hm W : Measurable (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ => ENNReal.ofReal
        (traceNorm (compressedWallTerm (by omega : 0 < T) (by omega : 0 < q) α labels P z.1 z.2 W))) :=
    (wall_norm_measurable (by omega) (by omega) α labels P W).ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ W ∈ anchoredWalls n T,
        traceNorm (compressedWallTerm (by omega : 0 < T) (by omega : 0 < q) α labels P z.1 z.2 W))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal (complete_compressed_wall_norm_le hn hT (by omega) α labels P z.1 z.2)
    _ = ∫⁻ z, ∑ W ∈ anchoredWalls n T, ENNReal.ofReal
        (traceNorm (compressedWallTerm (by omega : 0 < T) (by omega : 0 < q) α labels P z.1 z.2 W))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
      apply lintegral_congr
      intro z
      exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => traceNorm_nonneg _)
    _ = ∑ W ∈ anchoredWalls n T, ∫⁻ z, ENNReal.ofReal
        (traceNorm (compressedWallTerm (by omega : 0 < T) (by omega : 0 < q) α labels P z.1 z.2 W))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν :=
      lintegral_finset_sum _ (fun W _ => hm W)
    _ ≤ ∑ W ∈ anchoredWalls n T, ENNReal.ofReal (Real.sqrt (Fintype.card D) * wallWeight q labels W) := by
      apply Finset.sum_le_sum
      intro W hW
      exact wall_lintegral_bound μ ν (by omega) hq α hα hA hD hDA labels P hP W hW
    _ = _ := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        (fun W _ => mul_nonneg (Real.sqrt_nonneg _) (wallWeight_nonneg hq labels W))]

theorem spatialError_measurable (hn : 2 ≤ n) (hT : 2 ≤ T) (hq0 : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) :
    Measurable (spatialError (by omega : 0 < T) hq0 α labels P) := by
  have he : spatialMatrix (by omega : 0 < T) hq0 α labels P =
      fun z => ∑ W ∈ anchoredWalls n T,
        compressedWallTerm (by omega : 0 < T) hq0 α labels P z.1 z.2 W := by
    funext z
    exact complete_compressed_wall_expansion hn hT hq0 α labels P z.1 z.2
  have hc : Continuous (spatialMatrix (by omega : 0 < T) hq0 α labels P) := by
    rw [he]
    exact continuous_finset_sum _ (fun W _ => compressedWallTerm_continuous _ _ _ _ _ W)
  exact (continuous_traceNorm_hermitian _ hc (spatialMatrix_isHermitian _ _ _ _ _)).measurable

theorem spatialError_integrable (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    Integrable (spatialError (by omega : 0 < T) (by omega : 0 < q) α labels P)
      ((Measure.pi (fun _ : GateIndex n T => μ)).prod ν) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (spatialError_measurable hn hT (by omega) α labels P).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => traceNorm_nonneg _))).mp
  exact ne_of_lt ((global_lintegral_bound μ ν hn hT hq α hα hA hD hDA labels P hP).trans_lt
    ENNReal.ofReal_lt_top)

theorem global_integral_bound (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫ z, spatialError (by omega : 0 < T) (by omega : 0 < q) α labels P z
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      Real.sqrt (Fintype.card D) * ∑ W ∈ anchoredWalls n T, wallWeight q labels W := by
  have h := global_lintegral_bound μ ν hn hT hq α hα hA hD hDA labels P hP
  rw [← ofReal_integral_eq_lintegral_ofReal
    (spatialError_integrable μ ν hn hT hq α hα hA hD hDA labels P hP)
    (Filter.Eventually.of_forall (fun _ => traceNorm_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg (fun W _ => wallWeight_nonneg hq labels W)))).mp h

/-- The exact baseline label average corresponding to the actual effective
record space. Its inverse cardinality is q to minus the number of measured
physical edges; the subsequent physical Born identification uses the proved
homogeneous amplitude normalization. -/
noncomputable def recordMean (hT : 0 < T) (hq0 : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (η : Opportunity (2 * n) T → Bool)
    (P : Matrix D (Fin n → Fin q) ℂ) : ℝ :=
  (Fintype.card (EffectiveRecord q hT η) : ℝ)⁻¹ *
    ∑ r : EffectiveRecord q hT η, ∫ z,
      spatialError hT hq0 α (effectiveLabels hT η r) P z
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν

theorem recordMean_le (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (η : Opportunity (2 * n) T → Bool)
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    recordMean μ ν (by omega : 0 < T) (by omega : 0 < q) α η P ≤
      Real.sqrt (Fintype.card D) * ∑ W ∈ anchoredWalls n T,
        gamma q ^ markedCount n T W * survivalFactor (1 / Real.sqrt q)
          (graphMask (by omega : 0 < T) η) (spatialCrossings W) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hc : (Fintype.card (EffectiveRecord q (by omega : 0 < T) η) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold recordMean
  calc
    _ ≤ (Fintype.card (EffectiveRecord q (by omega : 0 < T) η) : ℝ)⁻¹ *
        ∑ _r : EffectiveRecord q (by omega : 0 < T) η,
          (Real.sqrt (Fintype.card D) * ∑ W ∈ anchoredWalls n T,
            gamma q ^ markedCount n T W * survivalFactor (1 / Real.sqrt q)
              (graphMask (by omega : 0 < T) η) (spatialCrossings W)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro r _
      have h := global_integral_bound μ ν hn hT hq α hα hA hD hDA
        (effectiveLabels (by omega : 0 < T) η r) P hP
      simpa only [wallWeight, effectiveLabels_isSome] using h
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- The spatial decoupling estimate with the literal source K and theta,
under the original site-time measurement masks and exact effective labels.
The estimate is uniform in circuit height once T is at least the half-width. -/
theorem raw_mask_spatial_decoupling (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      recordMean μ ν (by omega : 0 < T) (by omega : 0 < q) α η P) ≤
        K q p * Real.sqrt (Fintype.card D) * theta q p ^ n := by
  have hb := raw_spatial_wall_sum_le hn hT (by exact_mod_cast hq : (256 : ℝ) ≤ q) hp0 hp1
  calc
    _ ≤ ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
        (Real.sqrt (Fintype.card D) * ∑ W ∈ anchoredWalls n T,
          gamma q ^ markedCount n T W * survivalFactor (1 / Real.sqrt q)
            (graphMask (by omega : 0 < T) η) (spatialCrossings W)) := by
      apply Finset.sum_le_sum
      intro η _
      apply mul_le_mul_of_nonneg_left
        (recordMean_le μ ν hn (by omega) hq α hα hA hD hDA η P hP)
      exact maskMass_nonneg (fun _ => p) (fun _ => hp0) (fun _ => by linarith) η
    _ = Real.sqrt (Fintype.card D) *
        ∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
          ∑ W ∈ anchoredWalls n T, gamma q ^ markedCount n T W *
            survivalFactor (1 / Real.sqrt q) (graphMask (by omega : 0 < T) η) (spatialCrossings W) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro η _
      ring
    _ ≤ Real.sqrt (Fintype.card D) * (K q p * theta q p ^ n) :=
      mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = _ := by ring

end Research.QuantumSpatialDecoupling
