import Research.QuantumBrickworkChronology
import Research.BrickworkRecords

/-!
# The actual graph contraction and the original wire-record path sums

Diagonal support of each Bell/product edge is summed exactly. The resulting
common wire coefficient is independent of the record; original and effective
records act on it through their proved ownership-fiber projector factors.
-/

namespace Research.QuantumGraphRecords

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.BrickworkGraphMask Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumGraphResource
open Research.QuantumCylinderNetwork Research.QuantumBrickworkChronology
open Research.QuantumWireCoefficient Research.BrickworkSchedule

section Diagonal

variable {E : Type} [Fintype E] [DecidableEq E] {q : ℕ}

def diagonalEndpoints (x : E → Fin q) : E × Bool → Fin q := fun e => x e.1

noncomputable def edgeScales (labels : E → Option (Fin q)) : ℂ :=
  ∏ e, edgeScale (labels e)

noncomputable def edgeProjectors (labels : E → Option (Fin q)) (x : E → Fin q) : ℂ :=
  ∏ e, projectorCoeff (labels e) (x e)

omit [DecidableEq E] in
theorem edgeProduct_diagonal (labels : E → Option (Fin q)) (x y : E → Fin q) :
    (∏ e, edgeCoeff (labels e) (x e) (y e)) =
      if x = y then edgeScales labels * edgeProjectors labels y else 0 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [edgeCoeff_eq, edgeScales, edgeProjectors, Finset.prod_mul_distrib]
  · rw [if_neg hxy]
    obtain ⟨e, he⟩ : ∃ e, x e ≠ y e := by
      by_contra hn
      apply hxy
      funext e
      exact not_ne_iff.mp (not_exists.mp hn e)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [edgeCoeff_eq, if_neg he])

/-- Exact elimination of the diagonal support constraints on every real
wire, valid for an arbitrary finite coefficient multiplying the edges. -/
theorem sum_productEdgeAmplitude (labels : E → Option (Fin q))
    (F : (E × Bool → Fin q) → ℂ) :
    (∑ z : E × Bool → Fin q, productEdgeAmplitude labels z * F z) =
      edgeScales labels * ∑ x : E → Fin q, edgeProjectors labels x * F (diagonalEndpoints x) := by
  classical
  rw [← (endpointPairEquiv (E := E) (q := q)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [productEdgeAmplitude, endpointPairEquiv, Equiv.coe_fn_symm_mk,
    Bool.false_eq_true, if_false, if_true]
  simp_rw [edgeProduct_diagonal]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : (fun e : E × Bool => if e.2 then x e.1 else x e.1) = diagonalEndpoints x := by
    funext e
    simp [diagonalEndpoints]
  rw [he]
  ring

theorem edgeScale_normalization (hq : 0 < q) (m : Option (Fin q)) :
    edgeScale m = rootDim q ^ measured m * edgeScale (none : Option (Fin q)) := by
  cases m <;> simp [edgeScale, measured, rootDim_ne_zero hq]

omit [DecidableEq E] in
theorem edgeScales_normalization (hq : 0 < q) (labels : E → Option (Fin q)) :
    edgeScales labels = rootDim q ^ (∑ e, measured (labels e)) *
      edgeScales (fun _ : E => (none : Option (Fin q))) := by
  unfold edgeScales
  calc
    _ = ∏ e, rootDim q ^ measured (labels e) * edgeScale (none : Option (Fin q)) := by
      apply Finset.prod_congr rfl
      intro e _
      exact edgeScale_normalization hq (labels e)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Diagonal

variable {n T q : ℕ}

noncomputable def endpointKernel (hT : 0 < T)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) (c : RealEdge (2 * n) T × Bool → Fin q) : ℂ :=
  (if (fullVertexConfigurationEquiv hT c).1.1 = r then 1 else 0) *
  (if (fullVertexConfigurationEquiv hT c).1.2 = z then 1 else 0) *
  ∏ g, choiBra (U g).val ((fullVertexConfigurationEquiv hT c).2 g).1
    ((fullVertexConfigurationEquiv hT c).2 g).2

theorem physicalCoefficient_endpoint_sum (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    physicalCoefficient (graphCoefficient hT labels) U r z =
      ∑ c : RealEdge (2 * n) T × Bool → Fin q,
        productEdgeAmplitude labels c * endpointKernel hT U r z c := by
  classical
  rw [← (fullVertexConfigurationEquiv hT).symm.sum_comp]
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [endpointKernel, Equiv.apply_symm_apply, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

noncomputable def wireCoefficient (hT : 0 < T)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (x : RealEdge (2 * n) T → Fin q) :
    Matrix (Fin (2 * n) → Fin q) (Fin (2 * n) → Fin q) ℂ := fun r z =>
  edgeScales (fun _ : RealEdge (2 * n) T => (none : Option (Fin q))) *
    endpointKernel hT U r z (diagonalEndpoints x)

theorem physicalCoefficient_wire_sum (hT : 0 < T) (hq : 0 < q)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    physicalCoefficient (graphCoefficient hT labels) U r z =
      rootDim q ^ (∑ e, measured (labels e)) *
        ∑ x : RealEdge (2 * n) T → Fin q,
          edgeProjectors labels x * wireCoefficient hT U x r z := by
  rw [physicalCoefficient_endpoint_sum, sum_productEdgeAmplitude,
    edgeScales_normalization hq]
  simp only [wireCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem effectiveLabels_projectors (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT σ) (x : RealEdge (2 * n) T → Fin q) :
    edgeProjectors (effectiveLabels hT σ r) x = effectiveProjectorFactor hT σ r x := by
  classical
  unfold edgeProjectors
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => graphMask hT σ e = true)]
  have hno : (∏ e : {e : RealEdge (2 * n) T // ¬ graphMask hT σ e = true},
      projectorCoeff (effectiveLabels hT σ r e.val) (x e.val)) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    simp only [effectiveLabels, dif_neg e.property, projectorCoeff]
  rw [hno, mul_one]
  unfold effectiveProjectorFactor
  apply Finset.prod_congr rfl
  intro e _
  simp only [effectiveLabels, dif_pos e.property, projectorCoeff]

theorem circuitLabels_recordCount (hn : 0 < n) (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q)) :
    recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) =
      ∑ g : GateIndex n T,
        (measured (outgoingLabels hT labels g).1 + measured (outgoingLabels hT labels g).2) := by
  rw [Research.HaarBornLaw.core_recordCount_eq_sum, Finset.sum_range]
  simp only [circuitLabels, gateAt_fin]
  exact (schedule n T).sum_comp (fun g =>
    measured (outgoingLabels hT labels g).1 + measured (outgoingLabels hT labels g).2)

/-- The record exponent counts exactly the measured outgoing physical
edges. The real reference bonds are accounted for separately and vanish
from this count whenever their actual labels are `none`. -/
theorem measured_edges_eq_recordCount (hn : 0 < n) (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (href : ∀ i, labels (toArrival hT (.inl i)) = none) :
    (∑ e, measured (labels e)) =
      recordCount (circuitLabels hn hT labels) (Fintype.card (GateIndex n T)) := by
  rw [← (wireInventoryEquiv hT).symm.sum_comp, Fintype.sum_sum_type]
  have hi : (∑ i : Fin (2 * n),
      measured (labels ((wireInventoryEquiv hT).symm (.inl i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change measured (labels (toArrival hT (.inl i))) = 0
    rw [href i]
    rfl
  rw [hi, zero_add, circuitLabels_recordCount]
  rw [← (wireGateEquiv n T).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Fintype.sum_bool, wireGateEquiv, Equiv.coe_fn_symm_mk, outgoingLabels]
  exact Nat.add_comm _ _

theorem effective_referenceCoefficient (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT σ) :
    referenceCoefficient hT (effectiveLabels hT σ r) =
      referenceCoefficient hT (fun _ => (none : Option (Fin q))) := by
  funext a b
  unfold referenceCoefficient
  apply Finset.prod_congr rfl
  intro i _
  rw [show effectiveLabels hT σ r (toArrival hT (.inl i)) = none from
    effectiveLabels_reference hT σ r i]

/-- The effective record path sum uses the same original graph coefficient
and equals its actual chronological projected-gate amplitude. The apparent
resource normalization factor is derived and cancelled, not assumed. -/
theorem effectiveAmplitude_eq_physicalAmplitude (hn : 0 < n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (a b : Fin (2 * n) → Fin q) :
    effectiveAmplitude hT σ (wireCoefficient hT U) r a b =
      physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (circuitLabels hn hT (effectiveLabels hT σ r))
        (referenceCoefficient hT (fun _ => (none : Option (Fin q))))
        (Fintype.card (GateIndex n T)) a b := by
  have hs := physicalCoefficient_wire_sum hT hq (effectiveLabels hT σ r) U a b
  rw [physicalCoefficient_eq_physicalAmplitude hn hT hq] at hs
  rw [measured_edges_eq_recordCount hn hT (effectiveLabels hT σ r)
    (fun i => effectiveLabels_reference hT σ r i)] at hs
  simp_rw [effectiveLabels_projectors] at hs
  rw [effective_referenceCoefficient] at hs
  have hc := mul_left_cancel₀ (pow_ne_zero _ (rootDim_ne_zero hq)) hs
  simpa only [effectiveAmplitude, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hc.symm

/-- The consistent original-record wire sum equals the very same physical
effective circuit amplitude; inconsistent original records are separately
zero by `BrickworkRecords.inconsistent_amplitude_zero`. -/
theorem repeated_rawAmplitude_eq_physicalAmplitude (hn : 0 < n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool)
    (r : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (a b : Fin (2 * n) → Fin q) :
    rawAmplitude hT σ (wireCoefficient hT U) (repeatRecord hT σ r) a b =
      physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (circuitLabels hn hT (effectiveLabels hT σ r))
        (referenceCoefficient hT (fun _ => (none : Option (Fin q))))
        (Fintype.card (GateIndex n T)) a b := by
  rw [repeated_amplitude]
  exact effectiveAmplitude_eq_physicalAmplitude hn hT hq σ r U a b

end Research.QuantumGraphRecords
