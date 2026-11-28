import Research.QuantumReferencePurification
import Research.QuantumTracePrefix
import Research.QuantumKyFanTransport

/-!
# Spectral transfer on the original complete Born history tree

The auxiliary reference compression commutes with every physical Kraus
operation. Applying the established Haar transfer to the actual history
coefficients therefore costs precisely the encoded Born reference error.
-/

namespace Research.QuantumTemporalSpectralTransfer

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open MeasureTheory
open Research.BornConservation Research.InstrumentTree Research.QuantumCutCore
open Research.QuantumTraceNorm Research.QuantumTracePrefix Research.EncodedInput
open Research.QuantumEncoderLaw Research.QuantumSpectralBorn Research.QuantumInstrumentTransfer
open Research.QuantumReferencePurification Research.SpectralKyFan

variable {A S : ℕ → Type*} [∀ t, Fintype (A t)] [∀ t, Fintype (S t)]

omit [∀ t, Fintype (A t)] in
theorem amplitude_left_mul {R R' : Type*} [Fintype R]
    (M : Matrix R' R ℂ) (C : Matrix R (S 0) ℂ) (K : Instrument A S)
    (t : ℕ) (h : History A t) :
    amplitude (M * C) K t h = M * amplitude C K t h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases h with ⟨h, a⟩
    rw [amplitude, ih]
    simp only [branch, Matrix.mul_assoc, amplitude]

variable [∀ t, DecidableEq (S t)]

noncomputable def referenceSpectrumMean (C : Matrix (S 0) (S 0) ℂ)
    (K : Instrument A S) (t r : ℕ) : ℝ :=
  ∑ h : History A t, bornWeight (amplitude C K t h) *
    conditionalSchmidtMass (amplitude C K t h).transpose r

theorem weighted_reference_schmidtMass {R Q : Type*}
    [Fintype R] [DecidableEq R] [Fintype Q] (C : Matrix R Q ℂ) (r : ℕ) :
    bornWeight C * conditionalSchmidtMass C.transpose r = schmidtMass C.transpose r := by
  have h := born_weight_conditionalSchmidtMass C.transpose r
  rw [hsSq_transpose] at h
  exact h

theorem referenceSpectrumMean_nonneg (C : Matrix (S 0) (S 0) ℂ)
    (K : Instrument A S) (t r : ℕ) : 0 ≤ referenceSpectrumMean C K t r := by
  exact Finset.sum_nonneg (fun h _ =>
    mul_nonneg (bornWeight_nonneg _) (conditionalSchmidtMass_nonneg _ r))

theorem referenceSpectrumMean_le_mass (C : Matrix (S 0) (S 0) ℂ)
    (K : Instrument A S) (t r : ℕ) (hc : ∀ k, k < t → CompleteAt K k) :
    referenceSpectrumMean C K t r ≤ bornWeight C := by
  calc
    _ ≤ ∑ h : History A t, bornWeight (amplitude C K t h) := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_of_le_one_right (bornWeight_nonneg _) (conditionalSchmidtMass_le_one _ r)
    _ = _ := total_bornWeight C K t hc

variable {d : ℕ}

/-- Exact cost-one Born identification, before any random schedule average. -/
theorem meanTraceDeviation_eq_referenceCompression (hS : 0 < Fintype.card (S 0)) (hd : 0 < d)
    (P : Matrix (Fin d) (S 0) ℂ) (V : Matrix.unitaryGroup (S 0) ℂ)
    (K : Instrument A S) (t : ℕ) :
    meanTraceDeviation (encodedInput (haarEncoder P V)) K ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) t =
      ∑ h : History A t, traceNorm (Research.HaarCompression.haarCompression P
        (reference (amplitude bellOn K t h)) V) := by
  unfold meanTraceDeviation
  apply Finset.sum_congr rfl
  intro h _
  rw [← compressedBell_eq_encodedInput hS hd, amplitude_left_mul]
  exact (haar_compressed_reference_error (amplitude bellOn K t h) P V).symm

variable [MeasurableSpace (Matrix.unitaryGroup (S 0) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (S 0) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (S 0) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Actual history spectrum versus the independently chosen encoder's
actual reference deviation. Completeness is the ordinary physical Kraus
identity; it will be instantiated by the literal raw layer instrument. -/
theorem haar_bell_reference_transfer (hS : 0 < Fintype.card (S 0)) (hd : 0 < d)
    (P : Matrix (Fin d) (S 0) ℂ) (hP : P * P.conjTranspose = 1)
    (K : Instrument A S) (N r : ℕ) (hc : ∀ k, k < N → CompleteAt K k) :
    referenceSpectrumMean bellOn K N r ≤
      (r : ℝ) / d + (∫ V, meanTraceDeviation (encodedInput (haarEncoder P V)) K
        ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N ∂ν) / 2 := by
  classical
  have hE : (∑ h : History A N, compressionError ν P (amplitude bellOn K N h).transpose) =
      ∫ V, meanTraceDeviation (encodedInput (haarEncoder P V)) K
        ((d : ℝ)⁻¹ • (1 : Mat (Fin d))) N ∂ν := by
    unfold compressionError
    rw [← integral_finset_sum _ (fun h _ =>
      integrable_haar_compression_trace_error ν hd (amplitude bellOn K N h).transpose P)]
    apply integral_congr_ae
    filter_upwards [] with V
    simp_rw [physicalMarginal_transpose]
    exact (meanTraceDeviation_eq_referenceCompression hS hd P V K N).symm
  calc
    _ = ∑ h : History A N, schmidtMass (amplitude bellOn K N h).transpose r := by
      simp only [referenceSpectrumMean, weighted_reference_schmidtMass]
    _ ≤ ∑ h : History A N, ((r : ℝ) / d * hsSq (amplitude bellOn K N h).transpose +
        compressionError ν P (amplitude bellOn K N h).transpose / 2) :=
      Finset.sum_le_sum (fun h _ =>
        haar_compression_transfer_homogeneous ν hS hd P hP (amplitude bellOn K N h).transpose r)
    _ = _ := by
      simp_rw [hsSq_transpose]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hE]
      change (r : ℝ) / d * (∑ h : History A N, bornWeight (amplitude bellOn K N h)) + _ = _
      rw [total_bornWeight _ K N hc, bellOn_bornWeight hS, mul_one]

end Research.QuantumTemporalSpectralTransfer
