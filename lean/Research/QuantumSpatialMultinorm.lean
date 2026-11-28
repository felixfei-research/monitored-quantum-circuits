import Research.QuantumSpatialResource
import Research.QuantumSpatialRegister
import Research.QuantumSpatialCut
import Research.QuantumGraphMultinorm

/-!
# The product-input, output-half quantum interface estimate

The initial product vectors, free conditional coefficient matrix, retained
output-half register and protected cut factor are all explicitly constructed.
Free Haar outcomes integrate in L1 with exact mass one. The temporal
reference boundary is not used as the spatial retained boundary.
-/

namespace Research.QuantumSpatialMultinorm

attribute [local instance] Classical.propDecidable

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore
open Research.QuantumTensorization Research.QuantumMultinorm Research.QuantumFreeBorn
open Research.QuantumGraphResource Research.BrickworkGeometry
open Research.QuantumVertexRegister (GateIndex freeEndpoint freeEndpoint_decidable)
open Research.QuantumSpatialRegister

variable {n T q : ℕ} (hT : 0 < T) (hq : 0 < q)
variable (α : Fin (2 * n) → Fin q → ℂ)
variable (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
variable (labels : RealEdge (2 * n) T → Option (Fin q))
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
variable (hSpatial : ∀ e, S e → spatialEdge e)
variable (o : RealEdge (2 * n) T → Bool)
variable (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
  ¬ retainedEndpoint hT N o (e, true))

local instance physicalEdgeDecEq : DecidableEq (RealEdge (2 * n) T) := by infer_instance
local instance endpointDecEq : DecidableEq (RealEdge (2 * n) T × Bool) := by infer_instance
local instance restEndpointDecEq : DecidableEq (RestEnd S) := by infer_instance
local instance retainedEndpointDecEq : DecidableEq (Retained S (retainedEndpoint hT N o)) := by
  infer_instance
local instance tracedEndpointDecEq : DecidableEq (Traced S (retainedEndpoint hT N o)) := by
  infer_instance
local instance retainedMPred : DecidablePred (retainedEndpoint hT M o) :=
  retainedEndpoint_decidable hT M o
local instance retainedNPred : DecidablePred (retainedEndpoint hT N o) :=
  retainedEndpoint_decidable hT N o
local instance freePred : DecidablePred
    (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o)) :=
  freeEndpoint_decidable S _ _

abbrev InternalKept :=
  {j : Retained S (retainedEndpoint hT N o) //
    ¬ freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o) j} → Fin q

noncomputable def graphFreeCoefficients
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ)
      (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) :
    Matrix (InternalKept (q := q) hT S M N o) (Traced S (retainedEndpoint hT N o) → Fin q) ℂ :=
  freeOutput _ ((Research.QuantumSpatialResource.remainingCoefficients hq α labels S
    (retainedEndpoint hT N o)).submatrix (freeRegisterEquiv hT S M N o hS) (Equiv.refl _)) U

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

include hα hSpatial in
/-- Exact unit Born mass for the actual free gate contractions of a spatial
resource with arbitrary normalized product input vectors. -/
theorem graph_free_density_lintegral_one :
    (∫⁻ U, ENNReal.ofReal (hsSq (graphFreeCoefficients hT hq α labels S M N o hS U))
      ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) = 1 := by
  unfold graphFreeCoefficients
  rw [freeOutput_lintegral_mass μ hq, hsSq_reindex_rect,
    Research.QuantumSpatialResource.remainingCoefficients_mass hq α hα labels S
      (retainedEndpoint hT N o) hSpatial]
  simp

noncomputable def spatialDensity (hMN : ∀ g, M g → N g)
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ)
      (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) :
    Mat (Register (Pair q × Pair q) (Fin n → Fin q) (Fintype.card {g // M g})) := by
  let A := resourceCoefficients (fun e : Selected S => labels e.val)
    (graphFreeCoefficients hT hq α labels S M N o hS U)
  exact (A * A.conjTranspose).submatrix
    (protectedMarkedRegisterEquiv hT S M N hMN o hS)
    (protectedMarkedRegisterEquiv hT S M N hMN o hS)

variable {D : Type} [Fintype D] [DecidableEq D]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include hα hSpatial in
/-- The proved multi-interface estimate on the actual spatial product-input
resource and output-half register. The marked/free coordinate equivalences,
conditional purity and free Born mass are all derived. -/
theorem spatial_graph_multinorm (hq2 : 2 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1)
    (hMN : ∀ g, M g → N g) :
    (∫⁻ U, ENNReal.ofReal (∫ ω, traceNorm (interfaceOutput P (Fintype.card {g // M g})
      (spatialDensity hT hq α labels S M N o hS hMN U) ω)
        ∂(sampleMeasure μ (Fintype.card {g // M g})).prod ν)
      ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ (Fintype.card {g // M g}) *
          (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Selected S => labels e.val))) := by
  let C := Real.sqrt (Fintype.card D) *
    Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ (Fintype.card {g // M g}) *
      (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Selected S => labels e.val))
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫⁻ U, ENNReal.ofReal (C * hsSq (graphFreeCoefficients hT hq α labels S M N o hS U))
        ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g}) := by
      apply lintegral_mono
      intro U
      exact ENNReal.ofReal_le_ofReal
        (Research.QuantumGraphMultinorm.unnormalized_cut_traceNorm_bound μ ν hq2 hA hD hDA P hP
          (fun e : Selected S => labels e.val) _
          (protectedMarkedRegisterEquiv hT S M N hMN o hS)
          (graphFreeCoefficients hT hq α labels S M N o hS U))
    _ = ENNReal.ofReal C * ∫⁻ U,
        ENNReal.ofReal (hsSq (graphFreeCoefficients hT hq α labels S M N o hS U))
        ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g}) := by
      simp_rw [ENNReal.ofReal_mul hC]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C := by
      rw [graph_free_density_lintegral_one hT hq α hα labels S M N hSpatial o hS μ, mul_one]

end Research.QuantumSpatialMultinorm
