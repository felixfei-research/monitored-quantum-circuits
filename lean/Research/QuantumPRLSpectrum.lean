import Research.QuantumSpatialRawSpectrum
import Research.QuantumSpectralOptimization
import Research.QuantumUnitaryHaar

/-!
# The complete original-trajectory half-chain Schmidt-spectrum theorem

The observable is evaluated on the literal gate-layer and site-measurement
process. Its average includes independent original masks and gates, and all
original outcome records with their actual Born weights.
-/

namespace Research.QuantumPRLSpectrum

open scoped BigOperators
open MeasureTheory Research.HaarChoiCore Research.BrickworkMasks
open Research.TemporalCore Research.Constants Research.QuantumSpatialRawSpectrum
open Research.QuantumSpectralOptimization

variable {n T q : ℕ}

section GeneralHaar

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ))
variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
variable [MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ)]
variable (ν : Measure (Matrix.unitaryGroup (Fin n → Fin q) ℂ))
variable [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include ν in
/-- The manuscript's full top-R bound, with the integer compression
dimension constructed and every physical graph/Born dependency discharged. -/
theorem literal_raw_spectral_theorem (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    {R : ℕ} (hR : 1 ≤ R) (hRq : R ≤ q ^ n) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        min 1 (B q p * ((R : ℝ) * theta q p ^ (2 * n)) ^ (1 / (3 : ℝ))) := by
  obtain ⟨d, hd, hdq, hopt⟩ := manuscript_compression_choice hq hp0 hp1 n hR hRq
  apply le_min
  · exact literal_raw_spectral_mean_le_one μ hn (by omega) (by omega)
      hp0 (by linarith) α hα R
  · exact (literal_raw_spectral_all_dimensions μ ν hn hT hq hp0 hp1 α hα hd hdq R).trans hopt

include ν in
/-- The explicit numerical PRL spectral bound holds uniformly for every
deterministic finite T at least half the chain length. -/
theorem literal_raw_numerical_spectrum (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    {R : ℕ} (hR : 1 ≤ R) (hRq : R ≤ q ^ n) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean μ (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        min 1 (66 * ((R : ℝ) * (3 / 4 : ℝ) ^ (2 * n)) ^ (1 / (3 : ℝ))) := by
  exact (literal_raw_spectral_theorem μ ν hn hT hq hp0 hp1 α hα hR hRq).trans
    (min_le_min_left 1 (numerical_spectral_coefficient (by exact_mod_cast hq) hp0 hp1 _ _))

end GeneralHaar

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
variable [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]

/-- A fully instantiated Haar-circuit theorem: both the physical Haar law
and the auxiliary normalized Haar compression measure are constructed. -/
theorem haar_spectral_theorem (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    {R : ℕ} (hR : 1 ≤ R) (hRq : R ≤ q ^ n) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean Research.QuantumUnitaryHaar.normalizedHaar
        (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        min 1 (B q p * ((R : ℝ) * theta q p ^ (2 * n)) ^ (1 / (3 : ℝ))) := by
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ) := borel _
  letI : BorelSpace (Matrix.unitaryGroup (Fin n → Fin q) ℂ) := ⟨rfl⟩
  exact literal_raw_spectral_theorem Research.QuantumUnitaryHaar.normalizedHaar
    Research.QuantumUnitaryHaar.normalizedHaar hn hT hq hp0 hp1 α hα hR hRq

theorem haar_numerical_spectrum (hn : 2 ≤ n) (hT : n ≤ T) (hq : 256 ≤ q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 64)
    (α : Fin (2 * n) → Fin q → ℂ) (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    {R : ℕ} (hR : 1 ≤ R) (hRq : R ≤ q ^ n) :
    (∑ η : Opportunity (2 * n) T → Bool, maskMass (fun _ => p) η *
      rawSpectralMean Research.QuantumUnitaryHaar.normalizedHaar
        (by omega : 0 < n) (by omega : 0 < T) (by omega : 0 < q) α η R) ≤
        min 1 (66 * ((R : ℝ) * (3 / 4 : ℝ) ^ (2 * n)) ^ (1 / (3 : ℝ))) := by
  exact (haar_spectral_theorem hn hT hq hp0 hp1 α hα hR hRq).trans
    (min_le_min_left 1 (numerical_spectral_coefficient (by exact_mod_cast hq) hp0 hp1 _ _))

end Research.QuantumPRLSpectrum
