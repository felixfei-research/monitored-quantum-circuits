import Research.QuantumMultinorm
import Research.QuantumFreeBorn
import Research.QuantumVertexRegister

/-!
# Actual graph coefficients, free Born mass and the multi-interface norm

The free outcomes are integrated in L1 after the conditional quantum bound.
No nonzero-branch condition is necessary: the unnormalized Gram form keeps
zero-mass branches equal to zero. The boundary choice here is temporal: the
input reference is retained and the output boundary is traced.
-/

namespace Research.QuantumGraphMultinorm

open scoped BigOperators ENNReal Matrix ComplexOrder
open MeasureTheory Research.HaarChoiCore Research.QuantumCutCore
open Research.QuantumTensorization Research.QuantumMultinorm
open Research.QuantumGraphResource Research.QuantumVertexRegister Research.QuantumFreeBorn
open Research.BrickworkGeometry Kronecker

section RawBound

variable {q : ℕ} {A B C D E : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E]
variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [MeasurableSpace (Matrix.unitaryGroup A ℂ)] [BorelSpace (Matrix.unitaryGroup A ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable (ν : Measure (Matrix.unitaryGroup A ℂ)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- The actual unnormalized conditional bound. Its right-hand side is
linear in the actual free Born density, so averaging free outcomes costs
their L1 mass, with no L2 density penalty. -/
theorem unnormalized_cut_traceNorm_bound (hq : 2 ≤ q) (hA : 2 ≤ Fintype.card A)
    (hB : 0 < Fintype.card B) (hBA : Fintype.card B ≤ Fintype.card A)
    (P : Matrix B A ℂ) (hP : P * P.conjTranspose = 1)
    (labels : E → Option (Fin q)) (k : ℕ)
    (e : Register (Pair q × Pair q) A k ≃ (E → Fin q) × C)
    (χ : Matrix C D ℂ) :
    (∫ ω, traceNorm (interfaceOutput P k
      ((resourceCoefficients labels χ * (resourceCoefficients labels χ).conjTranspose).submatrix e e) ω)
        ∂(sampleMeasure μ k).prod ν) ≤
      (Real.sqrt (Fintype.card B) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k *
          (q : ℝ)⁻¹ ^ survivingCutCount labels)) * hsSq χ := by
  have hHerm := (Matrix.posSemidef_self_mul_conjTranspose
    (resourceCoefficients labels χ)).isHermitian.submatrix e
  have hpur : hsSq
      ((resourceCoefficients labels χ * (resourceCoefficients labels χ).conjTranspose).submatrix e e)
      ≤ (q : ℝ)⁻¹ ^ survivingCutCount labels * (hsSq χ) ^ 2 := by
    rw [hsSq_reindex, resource_marginal_factorization, hsSq_kronecker, cutDensity_purity (by omega)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [realTrace_gram] using
        purity_le_trace_sq (Matrix.posSemidef_self_mul_conjTranspose χ))
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) _)
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (2 : ℝ) ^ 4 ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqR 4
  have hγ : 0 ≤ ((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k :=
    pow_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by nlinarith)) _
  have hc : 0 ≤ (q : ℝ)⁻¹ ^ survivingCutCount labels :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) _
  have hsqrt : Real.sqrt
      (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k * hsSq
        ((resourceCoefficients labels χ * (resourceCoefficients labels χ).conjTranspose).submatrix e e))
      ≤ Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k *
        (q : ℝ)⁻¹ ^ survivingCutCount labels) * hsSq χ := by
    calc
      _ ≤ Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ k *
          ((q : ℝ)⁻¹ ^ survivingCutCount labels * (hsSq χ) ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpur hγ)
      _ = _ := by
        rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hγ hc), Real.sqrt_sq (hsSq_nonneg χ)]
  exact (interfaceOutput_traceNorm_bound μ ν hq hA hB hBA P hP k _ hHerm).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (Fintype.card B)))

end RawBound

section TemporalGraph

variable {n T q : ℕ} (hT : 0 < T)
variable (labels : RealEdge (2 * n) T → Option (Fin q))
variable (S : RealEdge (2 * n) T → Prop) (M N : GateIndex n T → Prop)
variable [DecidablePred S] [DecidablePred M] [DecidablePred N]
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
  freeOutput _ ((remainingCoefficients labels S (retainedEndpoint hT N o)).submatrix
    (freeRegisterEquiv hT S M N o hS) (Equiv.refl _)) U

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Exact unit free Born mass on the physical brick-wall graph with the
canonical four-port ordering. No coordinate equivalence is a premise. -/
theorem graph_free_density_integral_one (hq : 0 < q) :
    (∫ U, hsSq (graphFreeCoefficients hT labels S M N o hS U)
      ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) = 1 := by
  unfold graphFreeCoefficients
  generalize freeRegisterEquiv (q := q) hT S M N o hS = e
  exact original_free_density_integral_one (B := InternalKept (q := q) hT S M N o)
    μ hq labels S (retainedEndpoint hT N o) _
    e

theorem graph_free_density_lintegral_one (hq : 0 < q) :
    (∫⁻ U, ENNReal.ofReal (hsSq (graphFreeCoefficients hT labels S M N o hS U))
      ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) = 1 := by
  unfold graphFreeCoefficients
  generalize freeRegisterEquiv (q := q) hT S M N o hS = e
  rw [freeOutput_lintegral_mass (B := InternalKept (q := q) hT S M N o) μ hq]
  rw [hsSq_reindex_rect]
  rw [remainingCoefficients_mass hq labels S (retainedEndpoint hT N o)]
  simp

noncomputable def temporalDensity (hMN : ∀ g, M g → N g)
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ)
      (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) :
    Mat (Register (Pair q × Pair q) (Fin (2 * n) → Fin q) (Fintype.card {g // M g})) := by
  let A := resourceCoefficients (fun e : Selected S => labels e.val)
    (graphFreeCoefficients hT labels S M N o hS U)
  exact (A * A.conjTranspose).submatrix
    (protectedMarkedRegisterEquiv hT S M N hMN o hS)
    (protectedMarkedRegisterEquiv hT S M N hMN o hS)

variable {D : Type} [Fintype D] [DecidableEq D]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin (2 * n) → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Actual temporal graph multi-interface bound, including the full free
Haar outcomes at cost exactly one. The only cut input is explicit endpoint
incidence; the graph bases, Born normalization, conditional purity and
quantum tensor norm are all derived. This does not assert the separate
signed-cylinder expansion or the contour probability bound. -/
theorem temporal_graph_multinorm (hq : 2 ≤ q)
    (hA : 2 ≤ Fintype.card (Fin (2 * n) → Fin q))
    (hD : 0 < Fintype.card D) (hDA : Fintype.card D ≤ Fintype.card (Fin (2 * n) → Fin q))
    (P : Matrix D (Fin (2 * n) → Fin q) ℂ) (hP : P * P.conjTranspose = 1)
    (hMN : ∀ g, M g → N g) :
    (∫⁻ U, ENNReal.ofReal (∫ ω, traceNorm (interfaceOutput P (Fintype.card {g // M g})
      (temporalDensity hT labels S M N o hS hMN U) ω)
        ∂(sampleMeasure μ (Fintype.card {g // M g})).prod ν)
      ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g})) ≤
      ENNReal.ofReal (Real.sqrt (Fintype.card D) *
        Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ (Fintype.card {g // M g}) *
          (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Selected S => labels e.val))) := by
  classical
  let C := Real.sqrt (Fintype.card D) *
    Real.sqrt (((q : ℝ) ^ 4 / ((q : ℝ) ^ 4 - 1)) ^ (Fintype.card {g // M g}) *
      (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Selected S => labels e.val))
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫⁻ U, ENNReal.ofReal (C * hsSq (graphFreeCoefficients hT labels S M N o hS U))
        ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g}) := by
      apply lintegral_mono
      intro U
      exact ENNReal.ofReal_le_ofReal (unnormalized_cut_traceNorm_bound μ ν hq hA hD hDA P hP
        (fun e : Selected S => labels e.val) _
        (protectedMarkedRegisterEquiv hT S M N hMN o hS)
        (graphFreeCoefficients hT labels S M N o hS U))
    _ = ENNReal.ofReal C * ∫⁻ U, ENNReal.ofReal (hsSq (graphFreeCoefficients hT labels S M N o hS U))
        ∂sampleMeasure μ (Fintype.card {g : GateIndex n T // N g ∧ ¬ M g}) := by
      simp_rw [ENNReal.ofReal_mul hC]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal C := by
      rw [graph_free_density_lintegral_one hT labels S M N o hS μ (by omega), mul_one]

end TemporalGraph

end Research.QuantumGraphMultinorm
