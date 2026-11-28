import Research.QuantumBrickworkChronology
import Research.QuantumEncoderLaw
import Research.BrickworkRecords

/-!
# The actual reference-edge product is the normalized full Bell input

Every physical reference bond is unmeasured under the original raw mask.
Their product has precisely the finite-basis Bell normalization, so the
constructed graph-to-chronology equality starts from the original Bell input.
-/

namespace Research.QuantumBrickworkBell

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.BrickworkMasks Research.BrickworkGeometry
open Research.BrickworkWireEquiv Research.BrickworkRecords
open Research.QuantumVertexRegister Research.QuantumWireCoefficient
open Research.QuantumGraphReassociation Research.QuantumCylinderNetwork
open Research.QuantumBrickworkChronology Research.QuantumEncoderLaw

private theorem sqrt_nat_pow (q k : ℕ) :
    Real.sqrt ((q : ℝ) ^ k) = Real.sqrt (q : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg q) k), ih, pow_succ]

/-- Tensoring the original normalized one-site Bell factors yields exactly
the canonical Bell coefficient on the full physical configuration basis. -/
theorem product_bell_eq_bellOn {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
    (r z : I → Fin q) :
    (∏ i : I, edgeCoeff none (r i) (z i)) = bellOn (n := I → Fin q) r z := by
  classical
  have hdim : (Real.sqrt (Fintype.card (I → Fin q) : ℝ) : ℂ) =
      rootDim q ^ Fintype.card I := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, rootDim,
      sqrt_nat_pow, Complex.ofReal_pow]
  by_cases h : r = z
  · subst z
    simp only [edgeCoeff, if_true, Finset.prod_const, Finset.card_univ,
      bellOn, Matrix.smul_apply, Matrix.one_apply, hdim, smul_eq_mul, mul_one, inv_pow]
  · have hex : ∃ i, r i ≠ z i := by
      by_contra hn
      apply h
      funext i
      exact not_ne_iff.mp (fun hi => hn ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edgeCoeff, hi])]
    simp [bellOn, h]

/-- The raw measurement law leaves each actual reference edge unmeasured,
so no Bell-input condition is supplied as an additional premise. -/
theorem referenceCoefficient_effective_eq_bellOn {n T q : ℕ} (hT : 0 < T)
    (σ : Opportunity (2 * n) T → Bool) (b : EffectiveRecord q hT σ) :
    referenceCoefficient hT (effectiveLabels hT σ b) = bellOn (n := Fin (2 * n) → Fin q) := by
  funext r z
  unfold referenceCoefficient
  change (∏ i : Fin (2 * n), edgeCoeff
    (effectiveLabels hT σ b ((wireInventoryEquiv hT).symm (.inl i))) (r i) (z i)) = _
  simp_rw [effectiveLabels_reference]
  exact product_bell_eq_bellOn r z

/-- Literal original Bell-input Born trajectory of the actual chronological
brick-wall circuit, with the exact resource-normalization scalar. -/
theorem physicalCoefficient_effective_bell {n T q : ℕ} (hn : 0 < n) (hT : 0 < T)
    (hq : 0 < q) (σ : Opportunity (2 * n) T → Bool) (b : EffectiveRecord q hT σ)
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (r z : Fin (2 * n) → Fin q) :
    physicalCoefficient (graphCoefficient hT (effectiveLabels hT σ b)) U r z =
      rootDim q ^ recordCount (circuitLabels hn hT (effectiveLabels hT σ b))
        (Fintype.card (GateIndex n T)) *
        physicalAmplitude (circuitBasis hn hT) (circuitGates hn hT U)
          (circuitLabels hn hT (effectiveLabels hT σ b)) bellOn
          (Fintype.card (GateIndex n T)) r z := by
  rw [physicalCoefficient_eq_physicalAmplitude hn hT hq,
    referenceCoefficient_effective_eq_bellOn]

end Research.QuantumBrickworkBell
