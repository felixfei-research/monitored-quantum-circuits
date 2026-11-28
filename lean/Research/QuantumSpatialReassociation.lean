import Research.QuantumSpatialCoordinates

/-!
# The original spatial network equals its protected quantum contraction

The physical product-input coefficient tensor is regrouped and its actual
free Choi bras are contracted before the marked centered effects. All
retained, traced, free and cut bases are the explicitly verified spatial
coordinate maps, with no supplied matrix-factorization identity.
-/

namespace Research.QuantumSpatialReassociation

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTensorization
open Research.QuantumGraphResource Research.QuantumSpatialRegister
open Research.QuantumVertexRegister (GateIndex registerGateEquiv freeEndpoint)
open Research.QuantumCylinderNetwork Research.QuantumContractionOrder
open Research.QuantumSpatialCoordinates
open Research.BrickworkGeometry

section PhysicalFreeContraction

open Research.QuantumGateMeasure Research.QuantumPartitionContraction
open Research.QuantumSpatialMultinorm Kronecker

variable {n T q : ℕ} (hT : 0 < T) (hq0 : 0 < q)
variable (α : Fin (2 * n) → Fin q → ℂ)
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
variable (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
variable (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
  ¬ retainedEndpoint hT N o (e, true))
variable (labels : RealEdge (2 * n) T → Option (Fin q))
variable (hSpatial : ∀ e, S e → spatialEdge e)
variable (ho : ∀ e, ¬ spatialEdge e → o e = false)
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]

local instance physicalEdgeDecEq : DecidableEq (RealEdge (2 * n) T) := by infer_instance
local instance endpointDecEq : DecidableEq (RealEdge (2 * n) T × Bool) := by infer_instance
local instance restEndpointDecEq : DecidableEq (RestEnd S) := by infer_instance
local instance tracedEndpointDecEq :
    DecidableEq (Research.QuantumGraphResource.Traced S (retainedEndpoint hT N o)) := by infer_instance

noncomputable def postCutCoefficient (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    Matrix ((Selected S → Fin q) × InternalKept (q := q) hT S M N o)
      ((Selected S → Fin q) × (Research.QuantumGraphResource.Traced S (retainedEndpoint hT N o) → Fin q)) ℂ :=
  resourceCoefficients (fun e : Selected S => labels e.val)
    (graphFreeCoefficients hT hq0 α labels S M N o hS
      (gateSamples {g : GateIndex n T // N g ∧ ¬ M g} (fun g => U g.val)))

include hSpatial ho in
/-- The physical free Choi contraction of the original graph tensor is
exactly the protected cut tensor times the actual internal free output,
up to the explicit retained and traced coordinate bijections. -/
theorem postChoi_eq_cut_submatrix (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    postChoiCoefficient M N (graphCoefficient hT hq0 α labels) U =
      (postCutCoefficient hT hq0 α S M N o hS labels U).submatrix
        (postRowEquiv hT S M N hMN o hS) (traceColumnEquiv hT S M N hMN o hS) := by
  ext mr pb
  rcases mr with ⟨m, r⟩
  rcases pb with ⟨p, b⟩
  let rr := postRowEquiv hT S M N hMN o hS (m, r)
  let cc := traceColumnEquiv hT S M N hMN o hS (p, b)
  change (∑ f : Free M N → Pair q × Pair q,
      graphCoefficient hT hq0 α labels r b (joinConfig M N (f, (m, p))) *
        ∏ g : Free M N, choiBra (U g.val).val (f g).1 (f g).2) =
    cutAmplitude (fun e : Selected S => labels e.val) rr.1 cc.1 *
      graphFreeCoefficients hT hq0 α labels S M N o hS
        (gateSamples (Free M N) (fun g => U g.val)) rr.2 cc.2
  unfold graphFreeCoefficients
  rw [freeOutput_indexed]
  simp only [Matrix.submatrix_apply, Equiv.refl_apply, freeRegister_configuration]
  simp_rw [original_coefficient_partition hT S M N hMN o hS hq0 α labels hSpatial ho]
  simp only [joinConfig_free, joinConfig_marked, joinConfig_traced M N hMN]
  simp only [resourceCoefficients, mergedRow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change (cutAmplitude (fun e : Selected S => labels e.val) rr.1 cc.1 *
    Research.QuantumSpatialResource.remainingCoefficients hq0 α labels S (retainedEndpoint hT N o)
      ((Equiv.piEquivPiSubtypeProd
        (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o))
          (fun _ => Fin q)).symm (freeGateConfigurationEquiv hT S M N o hS f, rr.2)) cc.2) *
      (∏ g : Free M N, choiBra (U g.val).val (f g).1 (f g).2) = _
  ring

include hSpatial ho in
theorem postChoi_gram (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    postChoiCoefficient M N (graphCoefficient hT hq0 α labels) U *
        (postChoiCoefficient M N (graphCoefficient hT hq0 α labels) U).conjTranspose =
      (postCutCoefficient hT hq0 α S M N o hS labels U *
        (postCutCoefficient hT hq0 α S M N o hS labels U).conjTranspose).submatrix
          (postRowEquiv hT S M N hMN o hS) (postRowEquiv hT S M N hMN o hS) := by
  rw [postChoi_eq_cut_submatrix hT hq0 α S M N hMN o hS labels hSpatial ho,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

include hSpatial ho in
/-- Equality of the actual post-free Gram state and the state used in the
proved norm estimate, including its complete marked/output-half basis order. -/
theorem spatialDensity_eq_postChoiGram (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    spatialDensity hT hq0 α labels S M N o hS hMN
        (gateSamples (Free M N) (fun g => U g.val)) =
      (postChoiCoefficient M N (graphCoefficient hT hq0 α labels) U *
        (postChoiCoefficient M N (graphCoefficient hT hq0 α labels) U).conjTranspose).submatrix
          (registerGateEquiv (Pair q × Pair q) (Fin n → Fin q) (Marked M))
          (registerGateEquiv (Pair q × Pair q) (Fin n → Fin q) (Marked M)) := by
  rw [postChoi_gram hT hq0 α S M N hMN o hS labels hSpatial ho]
  ext a b
  simp only [Matrix.submatrix_apply, postRowEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

include hSpatial ho in
/-- The original mixed physical/centered/trace network is exactly the
recursive tensor map whose quantum norm has been proved. -/
theorem actual_network_eq_tensorOutput
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ) :
    contractionMultilinear (graphCoefficient hT hq0 α labels) (physicalPartitionEffect M N U) =
      tensorOutput Research.ChoiHilbertNorm.centeredChoi (Fintype.card (Marked M))
        (spatialDensity hT hq0 α labels S M N o hS hMN
          (gateSamples (Free M N) (fun g => U g.val)))
        (gateSamples (Marked M) (fun g => U g.val)) := by
  have hdual : dualEffect (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false) =
      Research.ChoiHilbertNorm.centeredChoi := by
    funext X V
    exact dualEffect_centeredChoi X V
  rw [actual_partition_contraction M N hq0 hMN]
  ext r s
  have ht := tensorOutput_indexed
    (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false)
    (spatialDensity hT hq0 α labels S M N o hS hMN
      (gateSamples (Free M N) (fun g => U g.val)))
    (fun g : Marked M => U g.val) r s
  rw [hdual] at ht
  rw [ht]
  simp only [spatialDensity_eq_postChoiGram hT hq0 α S M N hMN o hS labels hSpatial ho U,
    Matrix.submatrix_apply, Equiv.apply_symm_apply]

include hSpatial ho in
theorem compressed_network_eq_interfaceOutput {D : Type} [Fintype D] [DecidableEq D]
    (P : Matrix D (Fin n → Fin q) ℂ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (V : Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    Research.HaarCompression.haarCompression P
        (contractionMultilinear (graphCoefficient hT hq0 α labels) (physicalPartitionEffect M N U)) V =
      Research.QuantumMultinorm.interfaceOutput P (Fintype.card (Marked M))
        (spatialDensity hT hq0 α labels S M N o hS hMN
          (gateSamples (Free M N) (fun g => U g.val)))
        (gateSamples (Marked M) (fun g => U g.val), V) := by
  rw [actual_network_eq_tensorOutput hT hq0 α S M N hMN o hS labels hSpatial ho]
  rfl

end PhysicalFreeContraction


end Research.QuantumSpatialReassociation
