import Research.QuantumTemporalNetwork
import Research.BrickworkCylinderWeights
import Research.BrickworkRecords

/-!
# Complete temporal wall expansion of the actual compressed network

Every spin term is a concrete Hermitian matrix. The complete finite gate
spin sum is covered by actual positive walls, then recombined on the exact
intersection cylinders before any trace-norm triangle inequality is used.
-/

namespace Research.QuantumWallExpansion

open scoped BigOperators Matrix ComplexOrder ENNReal
open MeasureTheory
open Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTraceNorm
open Research.QuantumVertexRegister Research.QuantumCylinderNetwork
open Research.QuantumTemporalCut Research.QuantumPartitionContraction
open Research.BrickworkGeometry Research.BrickworkFaces Research.BrickworkFaceRealization
open Research.BrickworkCylinders Research.TemporalCore
open Research.BrickworkCylinderWeights Research.QuantumTemporalBudget
open Research.QuantumErasureResummation Research.BrickworkRecords

attribute [local instance] Classical.propDecidable

variable {n T q : ℕ}

noncomputable def familyCylinder (J : Finset (Finset (Edge (2 * n) T))) :
    Finset (GateIndex n T → Bool) :=
  Finset.univ.filter (fun θ => ∀ W ∈ J, θ ∈ gateCylinder W)

theorem mem_familyCylinder (J : Finset (Finset (Edge (2 * n) T)))
    (θ : GateIndex n T → Bool) : θ ∈ familyCylinder J ↔ ∀ W ∈ J, θ ∈ gateCylinder W := by
  simp [familyCylinder]

theorem familyCylinder_eq_inf (J : Finset (Finset (Edge (2 * n) T))) (hJ : J.Nonempty) :
    familyCylinder J = J.inf' hJ gateCylinder := by
  ext θ
  simp [familyCylinder]

noncomputable def familyEndpoints (J : Finset (Finset (Edge (2 * n) T))) :
    Finset (GateIndex n T) := J.biUnion gateEndpoints

/-- A nonempty intersection fixes exactly the union of the actual endpoint
gates. Every other gate remains free to recombine to its physical effect. -/
theorem familyCylinder_eq_spinCylinder
    (J : Finset (Finset (Edge (2 * n) T))) (θ : GateIndex n T → Bool)
    (hθ : θ ∈ familyCylinder J) :
    familyCylinder J = spinCylinder (familyEndpoints J) θ := by
  have ht := (mem_familyCylinder J θ).mp hθ
  ext χ
  simp only [mem_familyCylinder, spinCylinder, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc g hg
    obtain ⟨W, hW, hg⟩ := Finset.mem_biUnion.mp hg
    have hcg := (Finset.mem_filter.mp (hc W hW)).2 g hg
    have htg := (Finset.mem_filter.mp (ht W hW)).2 g hg
    exact hcg.trans htg.symm
  · intro hc W hW
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro g hg
    exact (hc g (Finset.mem_biUnion.mpr ⟨W, hW, hg⟩)).trans
      ((Finset.mem_filter.mp (ht W hW)).2 g hg)

theorem fixedWallVertex_gate_iff (J : Finset (Finset (Edge (2 * n) T)))
    (g : GateIndex n T) :
    fixedWallVertex J (Vertex.gate g.val.1 g.val.2) ↔ g ∈ familyEndpoints J := by
  simp [fixedWallVertex, familyEndpoints, gateEndpoints, gateVertex, embedVertex]

/-- The cylinder's three physical cases are exactly the protected-cut
partition: centered marked gates, free Choi gates, and identity trace gates. -/
theorem cylinder_effect_eq_partition
    (J : Finset (Finset (Edge (2 * n) T))) (θ : GateIndex n T → Bool)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    (fun g => if g ∈ familyEndpoints J then spinEffect (U g) (θ g)
      else choiEffect (U g).val) =
    physicalPartitionEffect
      (markedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v)))
      (retainedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v))) U := by
  funext g
  have hg : gateExtension θ (embedVertex (Vertex.gate g.val.1 g.val.2)) = θ g :=
    gateExtension_at_gate θ g
  simp only [physicalPartitionEffect, markedGates, retainedGates,
    fixedWallVertex_gate_iff, hg]
  by_cases hf : g ∈ familyEndpoints J <;> cases hb : θ g <;>
    simp [hf, spinEffect]

/-- Every nonzero intersection supplies the actual simultaneous complete
walls and the protected endpoint incidence needed by the norm estimate. -/
theorem family_cut_incidence (hT : 0 < T)
    (J : Finset (Finset (Edge (2 * n) T))) (hJ : J ⊆ positiveWalls n T)
    (θ : GateIndex n T → Bool) (hθ : θ ∈ familyCylinder J) :
    ∀ e, selectedCrossings J e →
      Research.QuantumVertexRegister.retainedEndpoint hT
        (markedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v)))
        (Research.QuantumGraphResource.cutOrientation edgeEnds
          (fun v => gateExtension θ (embedVertex v))) (e, false) ∧
      ¬ Research.QuantumVertexRegister.retainedEndpoint hT
        (retainedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v)))
        (Research.QuantumGraphResource.cutOrientation edgeEnds
          (fun v => gateExtension θ (embedVertex v))) (e, true) := by
  apply occurring_walls_cut_incidence hT J (gateExtension θ)
  · intro W hW
    exact ((positive_occurs_iff_mem_gateCylinder (hJ hW) θ).mpr
      ((mem_familyCylinder J θ).mp hθ W hW)).1
  · intro i
    rfl
  · intro i
    rfl

theorem family_marked_card_le (J : Finset (Finset (Edge (2 * n) T)))
    (hJ : J ⊆ positiveWalls n T) (θ : GateIndex n T → Bool)
    (hθ : θ ∈ familyCylinder J) :
    Fintype.card {g : GateIndex n T //
      markedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v)) g} ≤
      ∑ W ∈ J, markedCount n T W := by
  apply (markedGates_card_le_sum J (gateExtension θ)).trans
  apply Finset.sum_le_sum
  intro W hW
  rw [temporal_cylinder_minusGateVertices_eq θ W (hJ hW)
    ((mem_familyCylinder J θ).mp hθ W hW)]
  rfl

theorem selectedCrossings_iff_mem_union (J : Finset (Finset (Edge (2 * n) T)))
    (e : RealEdge (2 * n) T) :
    selectedCrossings J e ↔ e ∈ J.biUnion physicalCrossings := by
  simp [selectedCrossings, physicalCrossings]

/-- The survival exponent counts exactly the unmeasured selected physical
edges, on the same union used by the original-mask probability estimate. -/
theorem selected_survival_factor (J : Finset (Finset (Edge (2 * n) T)))
    (labels : RealEdge (2 * n) T → Option (Fin q)) (t : ℝ) :
    t ^ survivingCutCount (fun e : Research.QuantumGraphResource.Selected
      (selectedCrossings J) => labels e.val) =
      survivalFactor t (fun e => (labels e).isSome) (J.biUnion physicalCrossings) := by
  classical
  have hp : ((J.biUnion physicalCrossings).filter
      (fun e => (labels e).isSome = false)) =
      (J.biUnion physicalCrossings).filter (fun e => labels e = none) := by
    ext e
    cases labels e <;> simp
  rw [survivalFactor_eq_power_of_surviving_count, hp]
  congr 1
  let e : {e : Research.QuantumGraphResource.Selected (selectedCrossings J) //
      labels e.val = none} ≃ {e // e ∈ (J.biUnion physicalCrossings).filter
        (fun e => labels e = none)} := {
    toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr
      ⟨(selectedCrossings_iff_mem_union J a.val.val).mp a.val.property, a.property⟩⟩
    invFun := fun a => ⟨⟨a.val, (selectedCrossings_iff_mem_union J a.val).mpr
      (Finset.mem_filter.mp a.property).1⟩, (Finset.mem_filter.mp a.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_subtype (fun e : Research.QuantumGraphResource.Selected
    (selectedCrossings J) => labels e.val = none)).symm.trans
      ((Fintype.card_congr e).trans (Fintype.card_coe _))

theorem selected_survival_product (J : Finset (Finset (Edge (2 * n) T)))
    (hJ : compatible actualEnds (triangles (2 * n) T) J)
    (labels : RealEdge (2 * n) T → Option (Fin q)) (t : ℝ) :
    t ^ survivingCutCount (fun e : Research.QuantumGraphResource.Selected
      (selectedCrossings J) => labels e.val) =
      ∏ W ∈ J, survivalFactor t (fun e => (labels e).isSome) (physicalCrossings W) := by
  rw [selected_survival_factor]
  exact Finset.prod_biUnion (compatible_physical_cuts_disjoint hJ)

/-- The exact fourth-moment constant and the actual selected-cut purity
give the canonical product of wall weights, with shared marked gates
charged only once before the proved upper bound is applied. -/
theorem family_norm_coefficient_le (J : Finset (Finset (Edge (2 * n) T)))
    (hJ : J ⊆ positiveWalls n T) (θ : GateIndex n T → Bool)
    (hθ : θ ∈ familyCylinder J) (labels : RealEdge (2 * n) T → Option (Fin q))
    (hq : (256 : ℝ) ≤ q) :
    Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^
      Fintype.card {g : GateIndex n T //
        markedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v)) g} *
      (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Research.QuantumGraphResource.Selected
        (selectedCrossings J) => labels e.val)) ≤
      ∏ W ∈ J, (Research.Constants.gamma q ^ markedCount n T W *
        survivalFactor (1 / Real.sqrt q) (fun e => (labels e).isSome) (physicalCrossings W)) := by
  have hc : compatible actualEnds (triangles (2 * n) T) J :=
    intersecting_gate_cylinders_compatible J hJ
      ⟨θ, (mem_familyCylinder J θ).mp hθ⟩
  rw [cut_norm_coefficient hq, selected_survival_product J hc]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (gamma_ge_one hq) (family_marked_card_le J hJ θ hθ))
  apply Finset.prod_nonneg
  intro W _
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> positivity

variable {D : Type} [Fintype D] [DecidableEq D]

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

noncomputable def compressedSpinTerm (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) (θ : GateIndex n T → Bool) : Mat D :=
  Research.HaarCompression.haarCompression P
    (contractionMultilinear (graphCoefficient hT labels) (fun g => spinEffect (U g) (θ g))) V

noncomputable def compressedFamilyTerm (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)
    (J : Finset (Finset (Edge (2 * n) T))) : Mat D :=
  ∑ θ ∈ familyCylinder J, compressedSpinTerm hT labels P U V θ

theorem compressedSpinTerm_continuous (hT : 0 < T) (hq : 0 < q)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (θ : GateIndex n T → Bool) :
    Continuous (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
      compressedSpinTerm hT labels P z.1 z.2 θ) := by
  have hs : Continuous (fun U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ =>
      fun g => spinEffect (U g) (θ g)) :=
    continuous_pi (fun g => (continuous_spinEffect hq (θ g)).comp (continuous_apply g))
  have hn := (continuous_contraction (graphCoefficient hT labels)).comp hs
  have hc : Continuous (fun w : Mat (Fin (2 * n) → Fin q) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
      Research.HaarCompression.haarCompression P w.1 w.2) :=
    Research.HaarCompression.continuous_haarCompression P
  change Continuous ((fun w : Mat (Fin (2 * n) → Fin q) ×
    Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
      Research.HaarCompression.haarCompression P w.1 w.2) ∘
    (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
      (contractionMultilinear (graphCoefficient hT labels)
        (fun g => spinEffect (z.1 g) (θ g)), z.2)))
  exact hc.comp ((hn.comp continuous_fst).prodMk continuous_snd)

theorem compressedFamilyTerm_continuous (hT : 0 < T) (hq : 0 < q)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (J : Finset (Finset (Edge (2 * n) T))) :
    Continuous (fun z : (GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) ×
      Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ =>
      compressedFamilyTerm hT labels P z.1 z.2 J) :=
  continuous_finset_sum _ (fun θ _ => compressedSpinTerm_continuous hT hq labels P θ)

theorem compressedFamilyTerm_eq_partition (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)
    (J : Finset (Finset (Edge (2 * n) T))) (θ : GateIndex n T → Bool)
    (hθ : θ ∈ familyCylinder J) :
    compressedFamilyTerm hT labels P U V J =
      Research.HaarCompression.haarCompression P
        (contractionMultilinear (graphCoefficient hT labels) (physicalPartitionEffect
          (markedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v)))
          (retainedGates (fixedWallVertex J) (fun v => gateExtension θ (embedVertex v))) U)) V := by
  rw [compressedFamilyTerm, familyCylinder_eq_spinCylinder J θ hθ]
  change (∑ χ ∈ spinCylinder (familyEndpoints J) θ,
    Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient hT labels) (fun g => spinEffect (U g) (χ g))) V) = _
  rw [compressed_cylinder_recombination, cylinder_effect_eq_partition]

theorem compressedSpinTerm_isHermitian (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) (θ : GateIndex n T → Bool) :
    (compressedSpinTerm hT labels P U V θ).IsHermitian :=
  Research.HaarCompression.haarCompression_isHermitian P _
    (contraction_isHermitian _ _ (fun g => spinEffect_isHermitian (U g) (θ g))) V

theorem compressedFamilyTerm_isHermitian (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)
    (J : Finset (Finset (Edge (2 * n) T))) :
    (compressedFamilyTerm hT labels P U V J).IsHermitian := by
  unfold compressedFamilyTerm Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun θ _ =>
    (compressedSpinTerm_isHermitian hT labels P U V θ).eq)

/-- Exact full inclusion-exclusion expansion of the physical graph's
compressed Born Gram matrix. There is no uncovered spin remainder. -/
theorem complete_compressed_wall_expansion (hn : 2 ≤ n) (hT : 2 ≤ T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) :
    Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient (by omega : 0 < T) labels)
        (fun g => choiEffect (U g).val)) V =
      ∑ J : (positiveWalls n T).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.val.card + 1) •
          compressedFamilyTerm (by omega : 0 < T) labels P U V J.val := by
  have hall := compressed_cylinder_recombination
    (graphCoefficient (by omega : 0 < T) labels) U ∅ (fun _ => false) P V
  have he : Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient (by omega : 0 < T) labels)
        (fun g => choiEffect (U g).val)) V =
      ∑ θ, compressedSpinTerm (by omega : 0 < T) labels P U V θ := by
    simpa [spinCylinder, compressedSpinTerm] using hall.symm
  rw [he, full_gate_spin_inclusion_exclusion hn hT]
  apply Finset.sum_congr rfl
  intro J _
  rw [compressedFamilyTerm, familyCylinder_eq_inf J.val (Finset.mem_filter.mp J.property).2]

private theorem traceNorm_sign (A : Mat D) (k : ℕ) :
    traceNorm ((-1 : ℤ) ^ k • A) = traceNorm A := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_smul]
  · rw [h, neg_one_zsmul, traceNorm_neg]

/-- The trace-norm triangle inequality is used only after full free-spin
recombination on each genuine intersection cylinder. -/
theorem complete_compressed_wall_norm_le (hn : 2 ≤ n) (hT : 2 ≤ T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ) :
    traceNorm (Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient (by omega : 0 < T) labels)
        (fun g => choiEffect (U g).val)) V) ≤
      ∑ J : (positiveWalls n T).powerset.filter (·.Nonempty),
        traceNorm (compressedFamilyTerm (by omega : 0 < T) labels P U V J.val) := by
  rw [complete_compressed_wall_expansion hn hT]
  have ht := traceNorm_sum_le Finset.univ
    (fun J : (positiveWalls n T).powerset.filter (·.Nonempty) =>
      (-1 : ℤ) ^ (J.val.card + 1) •
        compressedFamilyTerm (by omega : 0 < T) labels P U V J.val) (by
      intro J _
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_zsmul,
        (compressedFamilyTerm_isHermitian (by omega : 0 < T) labels P U V J.val).eq])
  simpa only [traceNorm_sign] using ht

end Research.QuantumWallExpansion
