import Research.QuantumSpatialNetwork
import Research.BrickworkRecords

/-!
# The complete spatial single-wall matrix expansion

The actual product-input graph contraction on the left output half is
partitioned by the genuine anchored components. All free gate effects are
recombined before the trace-norm inequality is applied.
-/

namespace Research.QuantumSpatialExpansion

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTraceNorm
open Research.QuantumVertexRegister (GateIndex)
open Research.QuantumCylinderNetwork Research.QuantumPartitionContraction
open Research.BrickworkGeometry Research.BrickworkFaces Research.BrickworkCochain
open Research.BrickworkSpatialCylinders Research.QuantumSpatialCut
open Research.QuantumSpatialCoordinates Research.QuantumSpatialBudget
open Research.QuantumGraphResource Research.QuantumErasureResummation Research.TemporalCore

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ} {D : Type} [Fintype D] [DecidableEq D]

theorem cylinder_effect_eq_partition
    (W : Finset (Edge (2 * n) T)) (θ : GateIndex n T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    (fun g => if g ∈ spatialGateEndpoints W then spinEffect (U g) (θ g)
      else choiEffect (U g).val) =
    physicalPartitionEffect (markedGates θ W) (retainedGates θ W) U := by
  funext g
  simp only [physicalPartitionEffect, markedGates, retainedGates, spatialMinusGates,
    Finset.mem_filter]
  by_cases hf : g ∈ spatialGateEndpoints W <;> cases hb : θ g <;>
    simp [hf, spinEffect]

theorem selected_survival_factor (W : Finset (Edge (2 * n) T))
    (labels : RealEdge (2 * n) T → Option (Fin q)) (t : ℝ) :
    t ^ survivingCutCount (fun e : Selected (fun e => e ∈ spatialCrossings W) => labels e.val) =
      survivalFactor t (fun e => (labels e).isSome) (spatialCrossings W) := by
  classical
  have hp : (spatialCrossings W).filter (fun e => (labels e).isSome = false) =
      (spatialCrossings W).filter (fun e => labels e = none) := by
    ext e
    cases labels e <;> simp
  rw [survivalFactor_eq_power_of_surviving_count, hp]
  congr 1
  let e : {e : Selected (fun e => e ∈ spatialCrossings W) // labels e.val = none} ≃
      {e // e ∈ (spatialCrossings W).filter (fun e => labels e = none)} := {
    toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr ⟨a.val.property, a.property⟩⟩
    invFun := fun a => ⟨⟨a.val, (Finset.mem_filter.mp a.property).1⟩,
      (Finset.mem_filter.mp a.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_subtype (fun e : Selected (fun e => e ∈ spatialCrossings W) =>
    labels e.val = none)).symm.trans ((Fintype.card_congr e).trans (Fintype.card_coe _))

theorem wall_norm_coefficient (W : Finset (Edge (2 * n) T))
    (labels : RealEdge (2 * n) T → Option (Fin q)) (hq : (256 : ℝ) ≤ q) :
    Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^
      Fintype.card {g : GateIndex n T // markedGates (canonicalSpatialSpin n T W) W g} *
      (q : ℝ)⁻¹ ^ survivingCutCount
        (fun e : Selected (fun e => e ∈ spatialCrossings W) => labels e.val)) =
      Research.Constants.gamma q ^ markedCount n T W *
        survivalFactor (1 / Real.sqrt q) (fun e => (labels e).isSome) (spatialCrossings W) := by
  rw [Research.QuantumTemporalBudget.cut_norm_coefficient hq, selected_survival_factor,
    markedGates_card]
  rfl

private theorem continuous_contraction {G A B H : Type} [Fintype G] [Fintype A]
    [Fintype B] [Fintype H] [DecidableEq G] (Ψ : A → B → (G → H) → ℂ) :
    Continuous (fun E : G → Mat H => contractionMultilinear Ψ E) := by
  apply continuous_matrix
  intro r s
  simp only [contractionMultilinear_apply]
  apply continuous_finset_sum
  intro b _
  apply continuous_finset_sum
  intro x _
  apply continuous_finset_sum
  intro y _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro g _
  exact (continuous_apply (x g)).comp
    ((continuous_apply (y g)).comp (continuous_apply g))

private theorem continuous_spinEffect (hq : 0 < q) (b : Bool) :
    Continuous (fun U : Matrix.unitaryGroup (Pair q) ℂ => spinEffect U b) := by
  have hc : Continuous (fun U : Matrix.unitaryGroup (Pair q) ℂ => choiEffect U.val) := by
    apply continuous_matrix
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [choiEffect_entry hq]
    exact continuous_const.mul
      ((continuous_unitary_entry c d).mul (continuous_unitary_entry a b).star)
  cases b
  · exact hc.sub continuous_const
  · exact continuous_const


noncomputable def compressedSpinTerm (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) (θ : GateIndex n T → Bool) : Mat D :=
  Research.HaarCompression.haarCompression P
    (contractionMultilinear (graphCoefficient hT hq α labels) (fun g => spinEffect (U g) (θ g))) V

noncomputable def compressedWallTerm (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) (W : Finset (Edge (2 * n) T)) : Mat D :=
  ∑ θ ∈ spatialCylinder W, compressedSpinTerm hT hq α labels P U V θ

theorem compressedSpinTerm_continuous (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (θ : GateIndex n T → Bool) :
    Continuous (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ =>
      compressedSpinTerm hT hq α labels P z.1 z.2 θ) := by
  have hs : Continuous (fun U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ =>
      fun g => spinEffect (U g) (θ g)) :=
    continuous_pi (fun g => (continuous_spinEffect hq (θ g)).comp (continuous_apply g))
  have hn := (continuous_contraction (graphCoefficient hT hq α labels)).comp hs
  have hc : Continuous (fun w : Mat (Fin n → Fin q) × Matrix.unitaryGroup (Fin n → Fin q) ℂ =>
      Research.HaarCompression.haarCompression P w.1 w.2) :=
    Research.HaarCompression.continuous_haarCompression P
  change Continuous ((fun w : Mat (Fin n → Fin q) × Matrix.unitaryGroup (Fin n → Fin q) ℂ =>
    Research.HaarCompression.haarCompression P w.1 w.2) ∘
    (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ =>
      (contractionMultilinear (graphCoefficient hT hq α labels)
        (fun g => spinEffect (z.1 g) (θ g)), z.2)))
  exact hc.comp ((hn.comp continuous_fst).prodMk continuous_snd)

theorem compressedWallTerm_continuous (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (W : Finset (Edge (2 * n) T)) :
    Continuous (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin n → Fin q) ℂ =>
      compressedWallTerm hT hq α labels P z.1 z.2 W) :=
  continuous_finset_sum _ (fun θ _ => compressedSpinTerm_continuous hT hq α labels P θ)

theorem compressedWallTerm_eq_partition (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) (W : Finset (Edge (2 * n) T)) :
    compressedWallTerm hT hq α labels P U V W =
      Research.HaarCompression.haarCompression P
        (contractionMultilinear (graphCoefficient hT hq α labels) (physicalPartitionEffect
          (markedGates (canonicalSpatialSpin n T W) W)
          (retainedGates (canonicalSpatialSpin n T W) W) U)) V := by
  unfold compressedWallTerm spatialCylinder
  change (∑ θ ∈ spinCylinder (spatialGateEndpoints W) (canonicalSpatialSpin n T W),
    Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient hT hq α labels) (fun g => spinEffect (U g) (θ g))) V) = _
  rw [compressed_cylinder_recombination, cylinder_effect_eq_partition]

theorem compressedSpinTerm_isHermitian (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) (θ : GateIndex n T → Bool) :
    (compressedSpinTerm hT hq α labels P U V θ).IsHermitian :=
  Research.HaarCompression.haarCompression_isHermitian P _
    (contraction_isHermitian _ _ (fun g => spinEffect_isHermitian (U g) (θ g))) V

theorem compressedWallTerm_isHermitian (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) (W : Finset (Edge (2 * n) T)) :
    (compressedWallTerm hT hq α labels P U V W).IsHermitian := by
  unfold compressedWallTerm Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun θ _ =>
    (compressedSpinTerm_isHermitian hT hq α labels P U V θ).eq)

/-- The full physical graph matrix has an exact single-wall expansion on
the left output half. No uncovered spin term is discarded. -/
theorem complete_compressed_wall_expansion (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient (by omega : 0 < T) hq α labels)
        (fun g => choiEffect (U g).val)) V =
      ∑ W ∈ anchoredWalls n T, compressedWallTerm (by omega : 0 < T) hq α labels P U V W := by
  have hall := compressed_cylinder_recombination
    (graphCoefficient (by omega : 0 < T) hq α labels) U ∅ (fun _ => false) P V
  have he : Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient (by omega : 0 < T) hq α labels)
        (fun g => choiEffect (U g).val)) V =
      ∑ θ, compressedSpinTerm (by omega : 0 < T) hq α labels P U V θ := by
    simpa [spinCylinder, compressedSpinTerm] using hall.symm
  rw [he, full_spatial_gate_spin_sum hn hT]
  rfl

theorem complete_compressed_wall_norm_le (hn : 2 ≤ n) (hT : 2 ≤ T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    traceNorm (Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient (by omega : 0 < T) hq α labels)
        (fun g => choiEffect (U g).val)) V) ≤
      ∑ W ∈ anchoredWalls n T,
        traceNorm (compressedWallTerm (by omega : 0 < T) hq α labels P U V W) := by
  rw [complete_compressed_wall_expansion hn hT]
  exact traceNorm_sum_le _ _ (fun W _ => compressedWallTerm_isHermitian _ _ _ _ _ _ _ W)

end Research.QuantumSpatialExpansion
