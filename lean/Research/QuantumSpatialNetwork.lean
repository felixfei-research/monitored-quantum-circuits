import Research.QuantumSpatialReassociation
import Research.QuantumSpatialBudget

/-!
# Actual product-input spatial network terms under the original product Haar law

The finite tensor-register estimate is transported to the vertex-indexed
gate law by proved measurable coordinate identities. The norm integrand
is the original graph contraction, with its actual Choi and centered effects.
-/

namespace Research.QuantumSpatialNetwork

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore
open Research.QuantumTensorization Research.QuantumHaarTensorization
open Research.QuantumMultinorm Research.QuantumGraphResource
open Research.QuantumVertexRegister (GateIndex freeEndpoint freeEndpoint_decidable)
open Research.QuantumSpatialRegister Research.QuantumFreeBorn
open Research.QuantumSpatialMultinorm Research.QuantumGateMeasure
open Research.QuantumCylinderNetwork Research.QuantumPartitionContraction
open Research.QuantumSpatialReassociation Research.BrickworkGeometry
open Research.QuantumSpatialCoordinates

attribute [local instance] Classical.propDecidable

private theorem continuous_cut_gram {E A B C : Type*} [Fintype E] [DecidableEq E]
    [Fintype B] {q : ℕ} (m : E → Option (Fin q))
    (e : C → (E → Fin q) × A) :
    Continuous (fun χ : Matrix A B ℂ =>
      (resourceCoefficients m χ * (resourceCoefficients m χ).conjTranspose).submatrix e e) := by
  have hc : Continuous (fun χ : Matrix A B ℂ => resourceCoefficients m χ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun χ : Matrix A B ℂ => cutAmplitude m i.1 j.1 * χ i.2 j.2)
    exact continuous_const.mul ((continuous_apply j.2).comp (continuous_apply i.2))
  exact (hc.matrix_mul hc.matrix_conjTranspose).matrix_submatrix e e

private theorem variable_interface_measurable {A D Ω : Type}
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [MeasurableSpace Ω]
    {q : ℕ} [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [MeasurableSpace (Matrix.unitaryGroup A ℂ)] [BorelSpace (Matrix.unitaryGroup A ℂ)]
    (hq : 0 < q) (P : Matrix D A ℂ) (k : ℕ)
    (X : Ω → Mat (Register (Pair q × Pair q) A k)) (hX : Measurable X) :
    Measurable (fun z : Ω × (Samples (Matrix.unitaryGroup (Pair q) ℂ) k ×
      Matrix.unitaryGroup A ℂ) => interfaceOutput P k (X z.1) z.2) := by
  have ht : Measurable (fun z : Ω × (Samples (Matrix.unitaryGroup (Pair q) ℂ) k ×
      Matrix.unitaryGroup A ℂ) =>
      tensorOutput Research.ChoiHilbertNorm.centeredChoi k (X z.1) z.2.1) := by
    change Measurable ((fun p : Mat (Register (Pair q × Pair q) A k) ×
      Samples (Matrix.unitaryGroup (Pair q) ℂ) k =>
        tensorOutput Research.ChoiHilbertNorm.centeredChoi k p.1 p.2) ∘
      (fun z : Ω × (Samples (Matrix.unitaryGroup (Pair q) ℂ) k ×
        Matrix.unitaryGroup A ℂ) => (X z.1, z.2.1)))
    exact (measurable_tensorOutput Research.ChoiHilbertNorm.centeredChoi
      (measurable_centeredChoi_joint hq) k).comp
        ((hX.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hc : Measurable (fun w : Mat A × Matrix.unitaryGroup A ℂ =>
      Research.HaarCompression.haarCompression P w.1 w.2) :=
    (Research.HaarCompression.continuous_haarCompression P).measurable
  have hg : Measurable (fun z : Ω × (Samples (Matrix.unitaryGroup (Pair q) ℂ) k ×
      Matrix.unitaryGroup A ℂ) =>
      (tensorOutput Research.ChoiHilbertNorm.centeredChoi k (X z.1) z.2.1, z.2.2)) :=
    ht.prodMk (measurable_snd.comp measurable_snd)
  change Measurable ((fun w : Mat A × Matrix.unitaryGroup A ℂ =>
    Research.HaarCompression.haarCompression P w.1 w.2) ∘
      (fun z : Ω × (Samples (Matrix.unitaryGroup (Pair q) ℂ) k ×
        Matrix.unitaryGroup A ℂ) =>
        (tensorOutput Research.ChoiHilbertNorm.centeredChoi k (X z.1) z.2.1, z.2.2)))
  exact hc.comp hg

variable {n T q : ℕ} (hT : 0 < T) (hq0 : 0 < q)
variable (α : Fin (2 * n) → Fin q → ℂ)
variable (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
variable (hMN : ∀ g, M g → N g) (o : RealEdge (2 * n) T → Bool)
variable (hS : ∀ e, S e → retainedEndpoint hT M o (e, false) ∧
  ¬ retainedEndpoint hT N o (e, true))
variable (labels : RealEdge (2 * n) T → Option (Fin q))
variable (hSpatial : ∀ e, S e → spatialEdge e)
variable (ho : ∀ e, ¬ spatialEdge e → o e = false)
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

local instance physicalEdgeDecEq : DecidableEq (RealEdge (2 * n) T) := by infer_instance
local instance endpointDecEq : DecidableEq (RealEdge (2 * n) T × Bool) := by infer_instance
local instance restEndpointDecEq : DecidableEq (RestEnd S) := by infer_instance
local instance retainedEndpointDecEq : DecidableEq (Retained S (retainedEndpoint hT N o)) := by
  infer_instance
local instance tracedEndpointDecEq :
    DecidableEq (Research.QuantumGraphResource.Traced S (retainedEndpoint hT N o)) := by
  infer_instance
local instance retainedMPred : DecidablePred (retainedEndpoint hT M o) :=
  retainedEndpoint_decidable hT M o
local instance retainedNPred : DecidablePred (retainedEndpoint hT N o) :=
  retainedEndpoint_decidable hT N o
local instance freePred : DecidablePred
    (freeEndpoint S (retainedEndpoint hT M o) (retainedEndpoint hT N o)) :=
  freeEndpoint_decidable S _ _

theorem graphFreeCoefficients_measurable (hq : 0 < q) :
    Measurable (graphFreeCoefficients hT hq0 α labels S M N o hS) := by
  unfold graphFreeCoefficients
  exact (measurable_freeOutput_joint hq _).comp'
    (measurable_const.prodMk measurable_id)

theorem spatialDensity_measurable (hq : 0 < q) :
    Measurable (spatialDensity hT hq0 α labels S M N o hS hMN) := by
  have hf := continuous_cut_gram (B := Research.QuantumGraphResource.Traced S
    (retainedEndpoint hT N o) → Fin q) (fun e : Selected S => labels e.val)
      (protectedMarkedRegisterEquiv hT S M N hMN o hS)
  exact hf.measurable.comp' (graphFreeCoefficients_measurable hT hq0 α S M N o hS labels hq)

omit [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)] in
theorem spatialDensity_isHermitian
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) (Fintype.card (Free M N))) :
    (spatialDensity hT hq0 α labels S M N o hS hMN U).IsHermitian := by
  classical
  exact (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian.submatrix _

variable {D : Type} [Fintype D] [DecidableEq D]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]

theorem coordinate_traceNorm_measurable (hq : 0 < q)
    (P : Matrix D (Fin n → Fin q) ℂ) :
    Measurable (fun z : Samples (Matrix.unitaryGroup (Pair q) ℂ) (Fintype.card (Free M N)) ×
      (Samples (Matrix.unitaryGroup (Pair q) ℂ) (Fintype.card (Marked M)) ×
        Matrix.unitaryGroup (Fin n → Fin q) ℂ) =>
      traceNorm (interfaceOutput P (Fintype.card (Marked M))
        (spatialDensity hT hq0 α labels S M N o hS hMN z.1) z.2)) := by
  have hden := spatialDensity_measurable hT hq0 α S M N hMN o hS labels hq
  exact measurable_traceNorm_hermitian _
    (variable_interface_measurable hq P _ _ hden)
    (fun z => interfaceOutput_isHermitian P _ _
      (spatialDensity_isHermitian hT hq0 α S M N hMN o hS labels z.1) z.2)

variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
variable [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include hα hMN o hS hSpatial ho in
/-- The actual original graph term has the proved multi-interface norm on
the full vertex-indexed product Haar law. Its measurability, all discarded
gate integrations and the cut/free/marked matrix identification are derived. -/
theorem original_network_multinorm (hq : 2 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin n → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin n → Fin q))
    (P : Matrix D (Fin n → Fin q) ℂ) (hP : P * P.conjTranspose = 1) :
    (∫⁻ z, ENNReal.ofReal (traceNorm (Research.HaarCompression.haarCompression P
      (contractionMultilinear (graphCoefficient hT hq0 α labels)
        (physicalPartitionEffect M N z.1)) z.2))
        ∂(Measure.pi (fun _ : GateIndex n T => μ)).prod ν) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ (Fintype.card (Marked M)) *
          (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Selected S => labels e.val))) := by
  have hm := (coordinate_traceNorm_measurable hT hq0 α S M N hMN o hS labels
    (by omega : 0 < q) P).ennreal_ofReal
  simp_rw [compressed_network_eq_interfaceOutput hT hq0 α S M N hMN o hS labels hSpatial ho]
  have hmap := lintegral_gateCompressionCoordinates μ ν M N hMN
    (fun w => ENNReal.ofReal (traceNorm (interfaceOutput P (Fintype.card (Marked M))
      (spatialDensity hT hq0 α labels S M N o hS hMN w.1) w.2))) hm
  simp only [gateCompressionCoordinates, freeMarkedGateSamples,
    splitGateSamples_free, splitGateSamples_marked] at hmap
  rw [hmap]
  have hinner (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) (Fintype.card (Free M N))) :
      (∫⁻ ω, ENNReal.ofReal (traceNorm (interfaceOutput P (Fintype.card (Marked M))
        (spatialDensity hT hq0 α labels S M N o hS hMN U) ω))
          ∂(sampleMeasure μ (Fintype.card (Marked M))).prod ν) =
        ENNReal.ofReal (∫ ω, traceNorm (interfaceOutput P (Fintype.card (Marked M))
          (spatialDensity hT hq0 α labels S M N o hS hMN U) ω)
            ∂(sampleMeasure μ (Fintype.card (Marked M))).prod ν) := by
    apply (ofReal_integral_eq_lintegral_ofReal _
      (Filter.Eventually.of_forall (fun _ => traceNorm_nonneg _))).symm
    exact integrable_traceNorm_of_hsSq _ _
      (interfaceOutput_measurable (by omega) P _ _)
      (interfaceOutput_isHermitian P _ _
        (spatialDensity_isHermitian hT hq0 α S M N hMN o hS labels U))
      (interfaceOutput_integrable_hsSq μ ν hq hA hD hDA P hP _ _)
  simp_rw [hinner]
  exact spatial_graph_multinorm hT hq0 α hα labels S M N hSpatial o hS μ ν hq hA hD hDA P hP hMN

end Research.QuantumSpatialNetwork
