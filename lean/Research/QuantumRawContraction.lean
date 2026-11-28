import Research.QuantumRawFrontier

/-!
# Original raw-record path sums and diagonally weighted gate evolution

Both sides below are explicit finite coefficients. Original site-time
projectors are kept in the path sum; the weighted chronological expansion
is independently derived from actual embedded gate multiplication.
-/

namespace Research.QuantumRawContraction

open scoped BigOperators
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkRecords Research.QuantumVertexRegister
open Research.QuantumGraphResource Research.QuantumCylinderNetwork
open Research.QuantumGraphRecords Research.QuantumWireCoefficient
open Research.QuantumBrickworkChronology Research.BrickworkSchedule
open Research.QuantumWeightedChronology Research.QuantumChronological

variable {n T q : ℕ}

noncomputable def rawEndpointKernel (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (b : RawRecord q σ) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) (c : RealEdge (2 * n) T × Bool → Fin q) : ℂ :=
  rawProjectorFactor hT σ b (fun e => c (e, true)) * endpointKernel hT U r z c

theorem rawAmplitude_endpoint_sum (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (b : RawRecord q σ) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    rawAmplitude hT σ (wireCoefficient hT U) b r z =
      ∑ c : RealEdge (2 * n) T × Bool → Fin q,
        productEdgeAmplitude (fun _ => none) c * rawEndpointKernel hT σ b U r z c := by
  classical
  rw [sum_productEdgeAmplitude]
  simp only [edgeProjectors, projectorCoeff, Finset.prod_const_one, one_mul,
    rawEndpointKernel, diagonalEndpoints, rawAmplitude, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, wireCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Exact gate-coordinate expression of the original record wire sum.
The original graphOwner factors are evaluated at actual arrival values,
including every zero or repeated record. -/
theorem rawAmplitude_gate_sum (hT : 0 < T) (σ : Opportunity (2 * n) T → Bool)
    (b : RawRecord q σ) (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    rawAmplitude hT σ (wireCoefficient hT U) b r z =
      ∑ x : GateIndex n T → Pair q × Pair q,
        graphCoefficient hT (fun _ => none) r z x *
        rawProjectorFactor hT σ b (arrivalValue z x) *
        ∏ g, choiBra (U g).val (x g).1 (x g).2 := by
  classical
  rw [rawAmplitude_endpoint_sum, ← (fullVertexConfigurationEquiv hT).symm.sum_comp]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_lhs => rw [Fintype.sum_prod_type]
  simp only [rawEndpointKernel, endpointKernel, Equiv.apply_symm_apply,
    Research.QuantumGraphReassociation.fullVertex_configuration]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro x _
  rw [show (fun e : RealEdge (2 * n) T =>
      Research.QuantumGraphReassociation.vertexAssignment r z x (endpointSlotEquiv hT (e, true))) =
      arrivalValue z x from by
    funext e
    rw [← Research.QuantumGraphReassociation.fullVertex_configuration, fullVertex_arrival]]
  unfold graphCoefficient
  ring

/-- The independently defined weighted sequential resource amplitude,
in the original actual graph's gate coordinates. -/
theorem weightedResourceAmplitude_graph (hn : 0 < n) (hT : 0 < T)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (d : ℕ → (Fin (2 * n) → Fin q) → ℂ) (r z : Fin (2 * n) → Fin q) :
    weightedResourceAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
        (fun _ => (none, none)) d (referenceCoefficient hT (fun _ => none))
        (Fintype.card (GateIndex n T)) r z =
      ∑ x : GateIndex n T → Pair q × Pair q,
        graphCoefficient hT (fun _ => none) r z x *
        (∏ j : Fin (Fintype.card (GateIndex n T)),
          d j.val (reconstructed hn hT x (j.val + 1) z)) *
        ∏ g, choiBra (U g).val (x g).1 (x g).2 := by
  classical
  rw [weightedResourceAmplitude_eq_sum]
  let e : (GateIndex n T → Pair q × Pair q) ≃
      (Fin (Fintype.card (GateIndex n T)) → Pair q × Pair q) :=
    Equiv.arrowCongr (schedule n T).symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  have he : e x = fun j => x (schedule n T j) := by
    funext j
    simp [e]
  rw [he]
  have hlabels : (fun _ : ℕ => (none, none)) =
      circuitLabels hn hT (fun _ => (none : Option (Fin q))) := by
    funext j
    rfl
  rw [hlabels]
  have hw := weightedCoefficient_frontiers (circuitBasis hn hT)
    (circuitLabels hn hT (fun _ => none)) d (referenceCoefficient hT (fun _ => none))
    (fun j => x (gateAt hn hT j)) (Fintype.card (GateIndex n T)) r z
  simp only [gateAt_fin] at hw
  rw [hw, ← graphCoefficient_eq_sequentialCoefficient hn hT]
  change graphCoefficient hT (fun _ => none) r z x *
      (∏ j : Fin (Fintype.card (GateIndex n T)), d j.val (reconstructed hn hT x (j.val + 1) z)) *
      (∏ j : Fin (Fintype.card (GateIndex n T)),
        choiBra (circuitGates hn hT U j.val) (x (schedule n T j)).1 (x (schedule n T j)).2) = _
  congr 1
  simp only [circuitGates, gateAt_fin]
  exact (schedule n T).prod_comp (fun g => choiBra (U g).val (x g).1 (x g).2)

end Research.QuantumRawContraction
