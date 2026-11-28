import Research.QuantumWallExpansion

/-!
# Global temporal decoupling of the original Choi graph network

The geometric covering, exact matrix expansion, multi-interface norm and
compatible-wall weights are applied to the same finite graph contraction.
-/

namespace Research.QuantumTemporalDecoupling

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore
open Research.QuantumTraceNorm Research.QuantumVertexRegister Research.QuantumGraphResource
open Research.QuantumGateMeasure Research.QuantumTemporalCut
open Research.QuantumTemporalNetwork Research.QuantumWallExpansion
open Research.QuantumCylinderNetwork Research.BrickworkGeometry
open Research.BrickworkFaces Research.BrickworkFaceRealization Research.BrickworkCylinders
open Research.TemporalCore Research.QuantumTemporalBudget

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ} {D : Type} [Fintype D] [DecidableEq D]
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
local instance gateUnitarySecondCountable :
    SecondCountableTopology (Matrix.unitaryGroup (Pair q) ℂ) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

noncomputable def familyWeight (q : ℕ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (J : Finset (Finset (Edge (2 * n) T))) : ℝ :=
  ∏ W ∈ J, (Research.Constants.gamma q ^ markedCount n T W *
    survivalFactor (1 / Real.sqrt q) (fun e => (labels e).isSome) (physicalCrossings W))

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)] in
theorem familyWeight_nonneg (hq : 256 ≤ q)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (J : Finset (Finset (Edge (2 * n) T))) : 0 ≤ familyWeight q labels J := by
  apply Finset.prod_nonneg
  intro W _
  apply mul_nonneg
  · exact pow_nonneg (Research.Constants.gamma_pos_and_le (by exact_mod_cast hq)).1.le _
  · apply Finset.prod_nonneg
    intro e _
    split_ifs <;> positivity

theorem family_norm_measurable (hT : 0 < T) (hq : 0 < q)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (J : Finset (Finset (Edge (2 * n) T))) :
    Measurable (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
      traceNorm (compressedFamilyTerm hT labels P z.1 z.2 J)) := by
  exact (continuous_traceNorm_hermitian _
    (compressedFamilyTerm_continuous hT hq labels P J)
    (fun z => compressedFamilyTerm_isHermitian hT labels P z.1 z.2 J)).measurable

/-- Every genuine family term is bounded on the full independent gate law
by its canonical wall weights. The protected cut and all norm hypotheses
are derived from the actual intersection of gate cylinders. -/
theorem family_lintegral_bound (hT : 0 < T) (hq : 256 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin (2 * n) → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1)
    (J : Finset (Finset (Edge (2 * n) T))) (hJ : J ⊆ positiveWalls n T) :
    (∫⁻ z, ENNReal.ofReal (traceNorm (compressedFamilyTerm hT labels P z.1 z.2 J))
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) * familyWeight q labels J) := by
  classical
  by_cases hi : (familyCylinder J).Nonempty
  · obtain ⟨θ, hθ⟩ := hi
    let M := markedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v))
    let N := retainedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v))
    have hMN : ∀ g, M g → N g := marked_subset_retained _ _
    have hc := original_network_multinorm hT (selectedCrossings J) M N hMN
      (cutOrientation edgeEnds (fun v => gateExtension θ (embedVertex v)))
      (family_cut_incidence hT J hJ θ hθ) labels μ ν (by omega : 2 ≤ q)
      hA hD hDA P hP
    have he : (∫⁻ z, ENNReal.ofReal (traceNorm (compressedFamilyTerm hT labels P z.1 z.2 J))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) =
        ∫⁻ z, ENNReal.ofReal (traceNorm (Research.HaarCompression.haarCompression P
          (contractionMultilinear (graphCoefficient hT labels)
            (Research.QuantumPartitionContraction.physicalPartitionEffect M N z.1)) z.2))
            ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
      apply lintegral_congr
      intro z
      rw [compressedFamilyTerm_eq_partition hT labels P z.1 z.2 J θ hθ]
    rw [he]
    apply hc.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (family_norm_coefficient_le J hJ θ hθ labels (by exact_mod_cast hq))
      (Real.sqrt_nonneg _)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hi
    simp [compressedFamilyTerm, he, traceNorm, realTrace]

/-- Incompatible families contribute zero because their actual intersection
is empty. This is established before the probability average is taken. -/
theorem family_lintegral_compatible_bound (hT : 0 < T) (hq : 256 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin (2 * n) → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1)
    (J : Finset (Finset (Edge (2 * n) T))) (hJ : J ⊆ positiveWalls n T) :
    (∫⁻ z, ENNReal.ofReal (traceNorm (compressedFamilyTerm hT labels P z.1 z.2 J))
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      if compatible actualEnds (triangles (2 * n) T) J then
        ENNReal.ofReal (Real.sqrt (Fintype.card D) * familyWeight q labels J) else 0 := by
  classical
  by_cases hc : compatible actualEnds (triangles (2 * n) T) J
  · rw [if_pos hc]
    exact family_lintegral_bound μ ν hT hq hA hD hDA labels P hP J hJ
  · rw [if_neg hc]
    have he : familyCylinder J = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      exact hc (intersecting_gate_cylinders_compatible J hJ
        ⟨θ, (mem_familyCylinder J θ).mp hθ⟩)
    simp [compressedFamilyTerm, he, traceNorm, realTrace]

noncomputable def temporalMatrix (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) : Mat D :=
  Research.HaarCompression.haarCompression P
    (contractionMultilinear (graphCoefficient hT labels) (fun g => choiEffect (z.1 g).val)) z.2

noncomputable def temporalError (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) : ℝ :=
  traceNorm (temporalMatrix hT labels P z)

/-- The global trace-norm estimate for the actual graph network. Only
compatible families survive, so their erasures can subsequently be averaged
exactly before relaxing the family constraint. -/
theorem global_lintegral_bound (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin (2 * n) → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫⁻ z, ENNReal.ofReal (temporalError (by omega : 0 < T) labels P z)
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) *
        ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
          familyWeight q labels J) := by
  classical
  let F := (positiveWalls n T).powerset.filter (·.Nonempty)
  have hm (J : F) : Measurable (fun z :
      (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
        Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ => ENNReal.ofReal
      (traceNorm (compressedFamilyTerm (by omega : 0 < T) labels P z.1 z.2 J.val))) :=
    (family_norm_measurable (by omega) (by omega) labels P J.val).ennreal_ofReal
  have hs : (∑ J : F,
      if compatible actualEnds (triangles (2 * n) T) J.val then
        ENNReal.ofReal (Real.sqrt (Fintype.card D) * familyWeight q labels J.val) else 0) =
      ENNReal.ofReal (Real.sqrt (Fintype.card D) *
        ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
          familyWeight q labels J) := by
    let g := fun J : Finset (Finset (Edge (2 * n) T)) =>
      if compatible actualEnds (triangles (2 * n) T) J then
        ENNReal.ofReal (Real.sqrt (Fintype.card D) * familyWeight q labels J) else 0
    change (∑ J : F, g J.val) = _
    rw [Finset.sum_coe_sort]
    dsimp only [g]
    rw [← Finset.sum_filter]
    have hF : F.filter (compatible actualEnds (triangles (2 * n) T)) =
        compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T) := by
      ext J
      simp [F, compatibleFamilies, and_assoc]
    rw [hF, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun J _ => mul_nonneg (Real.sqrt_nonneg _) (familyWeight_nonneg hq labels J))]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (∑ J : F,
        traceNorm (compressedFamilyTerm (by omega : 0 < T) labels P z.1 z.2 J.val))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
      apply lintegral_mono
      intro z
      exact ENNReal.ofReal_le_ofReal (complete_compressed_wall_norm_le hn hT labels P z.1 z.2)
    _ = ∫⁻ z, ∑ J : F, ENNReal.ofReal
        (traceNorm (compressedFamilyTerm (by omega : 0 < T) labels P z.1 z.2 J.val))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν := by
      apply lintegral_congr
      intro z
      exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => traceNorm_nonneg _)
    _ = ∑ J : F, ∫⁻ z, ENNReal.ofReal
        (traceNorm (compressedFamilyTerm (by omega : 0 < T) labels P z.1 z.2 J.val))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν :=
      lintegral_finset_sum _ (fun J _ => hm J)
    _ ≤ ∑ J : F, if compatible actualEnds (triangles (2 * n) T) J.val then
        ENNReal.ofReal (Real.sqrt (Fintype.card D) * familyWeight q labels J.val) else 0 := by
      apply Finset.sum_le_sum
      intro J _
      exact family_lintegral_compatible_bound μ ν (by omega) hq hA hD hDA labels P hP J.val
        (Finset.mem_powerset.mp (Finset.mem_filter.mp J.property).1)
    _ = _ := hs

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)] in
theorem temporalMatrix_isHermitian (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) :
    (temporalMatrix hT labels P z).IsHermitian :=
  Research.HaarCompression.haarCompression_isHermitian P _
    (contraction_isHermitian _ _ (fun g => (choiEffect_posSemidef (z.1 g).val).isHermitian)) z.2

theorem temporalError_measurable (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 0 < q)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) :
    Measurable (temporalError (by omega : 0 < T) labels P) := by
  have he : temporalMatrix (by omega : 0 < T) labels P =
      fun z => ∑ J : (positiveWalls n T).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.val.card + 1) •
          compressedFamilyTerm (by omega : 0 < T) labels P z.1 z.2 J.val := by
    funext z
    exact complete_compressed_wall_expansion hn hT labels P z.1 z.2
  have hc : Continuous (temporalMatrix (by omega : 0 < T) labels P) := by
    rw [he]
    apply continuous_finset_sum
    intro J _
    exact (compressedFamilyTerm_continuous (by omega : 0 < T) hq labels P J.val).const_smul _
  exact (continuous_traceNorm_hermitian _ hc
    (temporalMatrix_isHermitian (by omega : 0 < T) labels P)).measurable

theorem temporalError_integrable (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin (2 * n) → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    Integrable (temporalError (by omega : 0 < T) labels P)
      ((Measure.pi (fun _ : GateIndex n T => μ)).prod ν) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (temporalError_measurable hn hT (by omega) labels P).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => traceNorm_nonneg _))).mp
  exact ne_of_lt ((global_lintegral_bound μ ν hn hT hq hA hD hDA labels P hP).trans_lt
    ENNReal.ofReal_lt_top)

theorem global_integral_bound (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 256 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin (2 * n) → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫ z, temporalError (by omega : 0 < T) labels P z
      ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      Real.sqrt (Fintype.card D) *
        ∑ J ∈ compatibleFamilies actualEnds (triangles (2 * n) T) (positiveWalls n T),
          familyWeight q labels J := by
  have h := global_lintegral_bound μ ν hn hT hq hA hD hDA labels P hP
  rw [← ofReal_integral_eq_lintegral_ofReal
    (temporalError_integrable μ ν hn hT hq hA hD hDA labels P hP)
    (Filter.Eventually.of_forall (fun _ => traceNorm_nonneg _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg (fun J _ => familyWeight_nonneg hq labels J)))).mp h

end Research.QuantumTemporalDecoupling
