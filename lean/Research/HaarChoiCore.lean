import Research.QuantumChannel
import Research.BornConservation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Pointwise Haar--Choi / Born correspondence for a finite two-site circuit

Gate placements are explicit basis equivalences separating two q-dimensional
wires from the untouched spectator. The physical circuit uses embedded gate
matrices and record projectors. The resource circuit independently contracts
the Choi bra and two normalized Bell/product edge tensors at every gate.
The input may be entangled with an arbitrary untouched reference.

The finite-network equality is pointwise in all gate matrices. Separately,
the local Haar first moment and Choi POVM completeness are derived from
normalized left-invariant integration on the actual unitary matrix group.
-/

namespace Research.HaarChoiCore

open scoped BigOperators Matrix ComplexOrder

abbrev Pair (q : ℕ) := Fin q × Fin q
abbrev Gate (q : ℕ) := Matrix (Pair q) (Pair q) ℂ
abbrev Labels (q : ℕ) := Option (Fin q) × Option (Fin q)

noncomputable def rootDim (q : ℕ) : ℂ := (Real.sqrt (q : ℝ) : ℂ)

/-- `none` is an unmeasured wire; `some m` is its retained measurement record. -/
def projectorCoeff {q : ℕ} (m : Option (Fin q)) (z : Fin q) : ℂ :=
  match m with
  | none => 1
  | some a => if z = a then 1 else 0

/-- Coefficients of the actual normalized Bell or fixed-label product resource. -/
noncomputable def edgeCoeff {q : ℕ} (m : Option (Fin q)) (a z : Fin q) : ℂ :=
  match m with
  | none => if a = z then (rootDim q)⁻¹ else 0
  | some b => if a = b ∧ z = b then 1 else 0

def measured {q : ℕ} (m : Option (Fin q)) : ℕ :=
  match m with
  | none => 0
  | some _ => 1

noncomputable def edgeScale {q : ℕ} (m : Option (Fin q)) : ℂ :=
  match m with
  | none => (rootDim q)⁻¹
  | some _ => 1

/-- D=q², so the normalized Choi vector is q⁻¹ vec(conj U). -/
noncomputable def choiVector {q : ℕ} (U : Gate q) (a b : Pair q) : ℂ :=
  (q : ℂ)⁻¹ * star (U a b)

/-- sqrt(N)=q², with N=q⁴. Conjugation makes this a measurement bra. -/
noncomputable def choiBra {q : ℕ} (U : Gate q) (a b : Pair q) : ℂ :=
  (q : ℂ) ^ 2 * star (choiVector U a b)

theorem rootDim_sq (q : ℕ) : rootDim q ^ 2 = (q : ℂ) :=
  Research.QuantumChannel.sqrt_dimension_sq q

theorem rootDim_ne_zero {q : ℕ} (hq : 0 < q) : rootDim q ≠ 0 :=
  Research.QuantumChannel.sqrt_dimension_ne_zero hq

theorem choiBra_eq {q : ℕ} (hq : 0 < q) (U : Gate q) (a b : Pair q) :
    choiBra U a b = (q : ℂ) * U a b := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [choiBra, choiVector, star_mul, star_star, star_inv₀, star_natCast]
  field_simp

/-- This diagonal support identity is derived from both edge-state definitions. -/
theorem edgeCoeff_eq {q : ℕ} (m : Option (Fin q)) (a z : Fin q) :
    edgeCoeff m a z =
      if a = z then edgeScale m * projectorCoeff m z else 0 := by
  cases m with
  | none => simp [edgeCoeff, edgeScale, projectorCoeff]
  | some b =>
    by_cases haz : a = z
    · subst a
      simp [edgeCoeff, edgeScale, projectorCoeff]
    · by_cases hzb : z = b
      · subst z
        simp [edgeCoeff, haz]
      · simp [edgeCoeff, hzb, haz]

theorem two_edge_scale {q : ℕ} (hq : 0 < q) (m : Labels q) :
    (q : ℂ) * edgeScale m.1 * edgeScale m.2 =
      rootDim q ^ (measured m.1 + measured m.2) := by
  have hn := rootDim_ne_zero hq
  have hs := rootDim_sq q
  rcases m with ⟨m₁, m₂⟩
  cases m₁ <;> cases m₂ <;> simp only [edgeScale, measured, Nat.zero_add,
    Nat.add_zero, pow_zero, pow_one, mul_one]
  all_goals rw [← hs]
  all_goals field_simp

/-- Actual two-site gate matrix in the full system basis. -/
noncomputable def embeddedGate {q : ℕ} {Q S : Type*} [DecidableEq S]
    (e : Q ≃ Pair q × S) (U : Gate q) : Matrix Q Q ℂ :=
  fun z w => U (e z).1 (e w).1 * if (e z).2 = (e w).2 then 1 else 0

/-- Physical gate application followed by the two retained record projectors. -/
noncomputable def physicalStep {q : ℕ} {Q S R : Type*} [Fintype Q]
    [DecidableEq S] (e : Q ≃ Pair q × S) (U : Gate q) (m : Labels q)
    (ψ : R → Q → ℂ) : R → Q → ℂ :=
  fun r z => projectorCoeff m.1 (e z).1.1 * projectorCoeff m.2 (e z).1.2 *
    (embeddedGate e U *ᵥ ψ r) z

/-- Independent resource contraction at a gate: sum over its output and input
legs, retaining the two normalized edge tensors on the outgoing wires. -/
noncomputable def resourceStep {q : ℕ} {Q S R : Type*}
    (e : Q ≃ Pair q × S) (U : Gate q) (m : Labels q)
    (ψ : R → Q → ℂ) : R → Q → ℂ :=
  fun r z => ∑ a : Pair q, ∑ b : Pair q,
    choiBra U a b * edgeCoeff m.1 a.1 (e z).1.1 *
      edgeCoeff m.2 a.2 (e z).1.2 * ψ r (e.symm (b, (e z).2))

/-- Embedded matrix multiplication equals the local gate contraction; all
spectator basis states except the unchanged one vanish in the sum. -/
theorem embeddedGate_mulVec {q : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]
    [DecidableEq S] (e : Q ≃ Pair q × S) (U : Gate q) (ψ : Q → ℂ) (z : Q) :
    (embeddedGate e U *ᵥ ψ) z =
      ∑ b : Pair q, U (e z).1 b * ψ (e.symm (b, (e z).2)) := by
  unfold Matrix.mulVec dotProduct
  rw [← e.symm.sum_comp]
  simp [embeddedGate, Fintype.sum_prod_type, ite_mul, mul_ite]

/-- The one-gate correspondence is calculated from the independent tensors. -/
theorem resourceStep_eq {q : ℕ} {Q S R : Type*} [Fintype Q] [Fintype S]
    [DecidableEq S] (hq : 0 < q) (e : Q ≃ Pair q × S) (U : Gate q)
    (m : Labels q) (ψ : R → Q → ℂ) (r : R) (z : Q) :
    resourceStep e U m ψ r z =
      rootDim q ^ (measured m.1 + measured m.2) * physicalStep e U m ψ r z := by
  simp only [resourceStep, choiBra_eq hq, edgeCoeff_eq, physicalStep,
    embeddedGate_mulVec, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← two_edge_scale hq m]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem physicalStep_scale {q : ℕ} {Q S R : Type*} [Fintype Q]
    [DecidableEq S] (e : Q ≃ Pair q × S) (U : Gate q) (m : Labels q)
    (ψ : R → Q → ℂ) (c : ℂ) (r : R) (z : Q) :
    physicalStep e U m (fun r z => c * ψ r z) r z =
      c * physicalStep e U m ψ r z := by
  simp only [physicalStep, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

noncomputable def physicalAmplitude {q : ℕ} {Q S R : Type*} [Fintype Q]
    [DecidableEq S] (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) : ℕ → R → Q → ℂ
  | 0 => ψ
  | n + 1 => physicalStep (e n) (U n) (m n) (physicalAmplitude e U m ψ n)

noncomputable def resourceAmplitude {q : ℕ} {Q S R : Type*}
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) : ℕ → R → Q → ℂ
  | 0 => ψ
  | n + 1 => resourceStep (e n) (U n) (m n) (resourceAmplitude e U m ψ n)

def recordCount {q : ℕ} (m : ℕ → Labels q) : ℕ → ℕ
  | 0 => 0
  | n + 1 => recordCount m n + measured (m n).1 + measured (m n).2

/-- Full finite-network amplitude identity, with two outgoing real edges per
gate. The arbitrary reference index is never acted on. -/
theorem resourceAmplitude_eq {q : ℕ} {Q S R : Type*} [Fintype Q] [Fintype S]
    [DecidableEq S] (hq : 0 < q) (e : ℕ → Q ≃ Pair q × S)
    (U : ℕ → Gate q) (m : ℕ → Labels q) (ψ : R → Q → ℂ) (G : ℕ) :
    resourceAmplitude e U m ψ G =
      fun r z => rootDim q ^ recordCount m G * physicalAmplitude e U m ψ G r z := by
  induction G with
  | zero => simp [resourceAmplitude, physicalAmplitude, recordCount]
  | succ n ih =>
    funext r z
    rw [resourceAmplitude, resourceStep_eq hq, ih, physicalStep_scale]
    simp only [physicalAmplitude, recordCount, pow_add]
    ring

/-- The actual physical branch matrix is the output projector times the
embedded gate, in that order. -/
noncomputable def physicalKraus {q : ℕ} {Q S : Type*} [Fintype Q]
    [DecidableEq Q] [DecidableEq S] (e : Q ≃ Pair q × S) (U : Gate q)
    (m : Labels q) : Matrix Q Q ℂ :=
  Matrix.diagonal (fun z => projectorCoeff m.1 (e z).1.1 *
    projectorCoeff m.2 (e z).1.2) * embeddedGate e U

theorem physicalStep_eq_mulVec {q : ℕ} {Q S R : Type*} [Fintype Q]
    [DecidableEq Q] [DecidableEq S] (e : Q ≃ Pair q × S) (U : Gate q)
    (m : Labels q) (ψ : R → Q → ℂ) (r : R) :
    physicalStep e U m ψ r = physicalKraus e U m *ᵥ ψ r := by
  rw [physicalKraus, ← Matrix.mulVec_mulVec]
  funext z
  rw [Matrix.mulVec_diagonal]
  rfl

/-- Chronological product of the actual projected gate matrices. -/
noncomputable def networkKraus {q : ℕ} {Q S : Type*} [Fintype Q]
    [DecidableEq Q] [DecidableEq S] (e : ℕ → Q ≃ Pair q × S)
    (U : ℕ → Gate q) (m : ℕ → Labels q) : ℕ → Matrix Q Q ℂ
  | 0 => 1
  | n + 1 => physicalKraus (e n) (U n) (m n) * networkKraus e U m n

theorem physicalAmplitude_eq_networkKraus {q : ℕ} {Q S R : Type*}
    [Fintype Q] [DecidableEq Q] [DecidableEq S]
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (m : ℕ → Labels q)
    (ψ : R → Q → ℂ) (G : ℕ) (r : R) :
    physicalAmplitude e U m ψ G r = networkKraus e U m G *ᵥ ψ r := by
  induction G with
  | zero => simp [physicalAmplitude, networkKraus]
  | succ n ih =>
    rw [physicalAmplitude, physicalStep_eq_mulVec]
    change physicalKraus (e n) (U n) (m n) *ᵥ physicalAmplitude e U m ψ n r = _
    rw [ih, Matrix.mulVec_mulVec]
    rfl

/-- Link to the already checked physical Born-reference coefficient convention. -/
theorem physicalAmplitude_eq_branch {q : ℕ} {Q S R : Type*}
    [Fintype Q] [DecidableEq Q] [DecidableEq S]
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (m : ℕ → Labels q)
    (ψ : R → Q → ℂ) (G : ℕ) :
    physicalAmplitude e U m ψ G =
      Research.BornConservation.branch ψ (networkKraus e U m G) := by
  funext r z
  rw [physicalAmplitude_eq_networkKraus]
  simp only [Research.BornConservation.branch, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- Reference-first Kronecker action agrees exactly with the coefficient
convention used by the circuit recursion. -/
theorem reference_tensor_action {Q R : Type*} [Fintype Q] [Fintype R]
    [DecidableEq R] (K : Matrix Q Q ℂ) (ψ : R → Q → ℂ) (r : R) (z : Q) :
    (Matrix.kronecker (1 : Matrix R R ℂ) K *ᵥ (fun rz => ψ rz.1 rz.2)) (r, z) =
      (K *ᵥ ψ r) z := by
  simp [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

/-- Full tensor-vector statement with any untouched reference, obtained from
the independently contracted finite resource network. -/
theorem resourceAmplitude_tensor {q : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    [DecidableEq R] (hq : 0 < q) (e : ℕ → Q ≃ Pair q × S)
    (U : ℕ → Gate q) (m : ℕ → Labels q) (ψ : R → Q → ℂ) (G : ℕ)
    (r : R) (z : Q) :
    resourceAmplitude e U m ψ G r z = rootDim q ^ recordCount m G *
      (Matrix.kronecker (1 : Matrix R R ℂ) (networkKraus e U m G) *ᵥ
        (fun rz => ψ rz.1 rz.2)) (r, z) := by
  rw [resourceAmplitude_eq hq, reference_tensor_action]
  dsimp only
  rw [physicalAmplitude_eq_networkKraus]

/-- The manuscript's Bell-reference version uses the very same normalized
Bell vector as the checked channel-fidelity module. Its input normalization
is present on both sides and contributes no extra q factor. -/
theorem resourceAmplitude_bell {q a : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hq : 0 < q) (e : ℕ → Fin a ≃ Pair q × S) (U : ℕ → Gate q)
    (m : ℕ → Labels q) (G : ℕ) (r z : Fin a) :
    resourceAmplitude e U m (fun r z => Research.QuantumChannel.bellVector a (r, z)) G r z =
      rootDim q ^ recordCount m G *
        (Matrix.kronecker (1 : Matrix (Fin a) (Fin a) ℂ) (networkKraus e U m G) *ᵥ
          Research.QuantumChannel.bellVector a) (r, z) :=
  resourceAmplitude_tensor hq e U m _ G r z

noncomputable def amplitudeWeight {R Q : Type*} [Fintype R] [Fintype Q]
    (ψ : R → Q → ℂ) : ℝ := ∑ r, ∑ z, Complex.normSq (ψ r z)

theorem rootDim_normSq (q : ℕ) : Complex.normSq (rootDim q) = (q : ℝ) := by
  simp only [rootDim, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- The resource outcome density is exactly q^k times the physical Born
weight for every fixed record and every fixed array of gate matrices. -/
theorem resourceWeight_eq {q : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq S]
    (hq : 0 < q) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) (G : ℕ) :
    amplitudeWeight (resourceAmplitude e U m ψ G) =
      (q : ℝ) ^ recordCount m G * amplitudeWeight (physicalAmplitude e U m ψ G) := by
  rw [resourceAmplitude_eq hq]
  simp only [amplitudeWeight, Complex.normSq_mul, map_pow, rootDim_normSq,
    Finset.mul_sum]

/-- Auxiliary uniform label weight cancels the resource normalization
pointwise. Thus the equality survives any subsequent gate distribution. -/
theorem restored_record_weight {q : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq S]
    (hq : 0 < q) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (m : ℕ → Labels q) (ψ : R → Q → ℂ) (G : ℕ) :
    ((q : ℝ) ^ recordCount m G)⁻¹ * amplitudeWeight (resourceAmplitude e U m ψ G) =
      amplitudeWeight (physicalAmplitude e U m ψ G) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [resourceWeight_eq hq]
  field_simp

/-- Each edge tensor used in the resource contraction is normalized. -/
theorem edgeCoeff_normalized {q : ℕ} (hq : 0 < q) (m : Option (Fin q)) :
    (∑ a : Fin q, ∑ z : Fin q, Complex.normSq (edgeCoeff m a z)) = 1 := by
  cases m with
  | none =>
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    simp only [edgeCoeff, apply_ite, map_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      map_inv₀, rootDim_normSq]
    exact mul_inv_cancel₀ hqR
  | some b =>
    simp only [edgeCoeff, apply_ite, map_one, map_zero, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

/-- For actual unitary gates the specified Choi vector has unit norm.
Only its finite matrix unitarity is used, with no Haar-moment premise. -/
theorem choiVector_normalized {q : ℕ} (hq : 0 < q) (U : Gate q)
    (hU : U.conjTranspose * U = 1) :
    (∑ a : Pair q, ∑ b : Pair q, Complex.normSq (choiVector U a b)) = 1 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have htrace : (Research.BornConservation.bornWeight U : ℂ) = (q : ℂ) ^ 2 := by
    rw [← Research.BornConservation.trace_reference]
    change Matrix.trace (U * U.conjTranspose) = _
    rw [Matrix.trace_mul_comm, hU, Matrix.trace_one]
    simp only [Pair, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]
  have hweight : Research.BornConservation.bornWeight U = (q : ℝ) ^ 2 := by
    exact_mod_cast htrace
  simp only [choiVector, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
    Complex.normSq_inv, Complex.normSq_natCast, ← Finset.mul_sum]
  change ((q : ℝ) * q)⁻¹ * Research.BornConservation.bornWeight U = _
  rw [hweight]
  field_simp

/-! ## Haar first moment derived from invariance on the actual unitary group -/

open MeasureTheory

noncomputable def rowSign {n : Type*} [Fintype n] [DecidableEq n] (a : n) :
    Matrix n n ℂ := Matrix.diagonal (fun i => if i = a then -1 else 1)

theorem rowSign_unitary {n : Type*} [Fintype n] [DecidableEq n] (a : n) :
    rowSign a ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [rowSign, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a <;> simp [Matrix.diagonal, hi]
  · simp [Matrix.diagonal, hij]

noncomputable def signUnitary {n : Type*} [Fintype n] [DecidableEq n] (a : n) :
    Matrix.unitaryGroup n ℂ := ⟨rowSign a, rowSign_unitary a⟩

theorem signUnitary_mul_entry {n : Type*} [Fintype n] [DecidableEq n]
    (a : n) (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    (signUnitary a * U) i j = (if i = a then -1 else 1) * U i j := by
  change (rowSign a * U.val) i j = _
  exact Matrix.diagonal_mul _ _ _ _

noncomputable def rowPermutation {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ n) : Matrix n n ℂ := (1 : Matrix n n ℂ).submatrix e id

theorem rowPermutation_unitary {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ n) :
    rowPermutation e ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [rowPermutation, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_one]
  change (1 : Matrix n n ℂ).submatrix e (Equiv.refl n) *
    (1 : Matrix n n ℂ).submatrix (Equiv.refl n) e = 1
  rw [Matrix.submatrix_mul_equiv, mul_one, Matrix.submatrix_one_equiv]

noncomputable def permutationUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ n) : Matrix.unitaryGroup n ℂ := ⟨rowPermutation e, rowPermutation_unitary e⟩

theorem permutationUnitary_mul_entry {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ n) (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    (permutationUnitary e * U) i j = U (e i) j := by
  change ((1 : Matrix n n ℂ).submatrix e (Equiv.refl n) * U.val) i j = _
  rw [Matrix.one_submatrix_mul _ (Equiv.refl n)]
  rfl

theorem continuous_unitary_entry {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ => U a b) := by
  exact (continuous_apply_apply a b).comp continuous_subtype_val

/-- Integrability follows from actual unitarity, not a supplied moment or
integrability assumption. The measurable structure is the ordinary Borel one. -/
theorem integrable_unitary_entry_product {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
    (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ] (a b c d : n) :
    Integrable (fun U : Matrix.unitaryGroup n ℂ => U a b * star (U c d)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (((continuous_unitary_entry a b).mul (continuous_unitary_entry c d).star).aestronglyMeasurable)
  filter_upwards [] with U
  rw [norm_mul, norm_star]
  exact (mul_le_mul (entry_norm_bound_of_unitary U.prop a b)
    (entry_norm_bound_of_unitary U.prop c d) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem haar_entry_product_offdiag {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
    (μ : Measure (Matrix.unitaryGroup n ℂ)) [μ.IsMulLeftInvariant]
    (a b c d : n) (hac : a ≠ c) :
    (∫ U : Matrix.unitaryGroup n ℂ, U a b * star (U c d) ∂μ) = 0 := by
  apply integral_eq_zero_of_mul_left_eq_neg (g := signUnitary a)
  intro U
  simp [signUnitary_mul_entry, Ne.symm hac]

theorem haar_entry_product_same_row {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
    (μ : Measure (Matrix.unitaryGroup n ℂ)) [μ.IsMulLeftInvariant] (a c b d : n) :
    (∫ U : Matrix.unitaryGroup n ℂ, U a b * star (U a d) ∂μ) =
      ∫ U : Matrix.unitaryGroup n ℂ, U c b * star (U c d) ∂μ := by
  have h := integral_mul_left_eq_self (μ := μ)
    (fun U : Matrix.unitaryGroup n ℂ => U a b * star (U a d))
    (permutationUnitary (Equiv.swap a c))
  simpa only [permutationUnitary_mul_entry, Equiv.swap_apply_left] using h.symm

theorem unitary_column_sum {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (b d : n) :
    (∑ a, U a b * star (U a d)) = if b = d then 1 else 0 := by
  have h := congrFun₂ U.prop.1 d b
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, mul_comm, eq_comm, Complex.star_def] using h

/-- Normalized Haar first moment, derived from row invariance and U†U=I.
No entrywise integration identity is among the hypotheses. -/
theorem haar_entry_product {n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace (Matrix.unitaryGroup n ℂ)] [BorelSpace (Matrix.unitaryGroup n ℂ)]
    (μ : Measure (Matrix.unitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (a b c d : n) :
    (∫ U : Matrix.unitaryGroup n ℂ, U a b * star (U c d) ∂μ) =
      if a = c ∧ b = d then (Fintype.card n : ℂ)⁻¹ else 0 := by
  by_cases hac : a = c
  · subst c
    have hcard : (Fintype.card n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨a⟩))
    have hsum : (Fintype.card n : ℂ) *
        (∫ U : Matrix.unitaryGroup n ℂ, U a b * star (U a d) ∂μ) =
        if b = d then 1 else 0 := by
      calc
        _ = ∑ i : n, ∫ U : Matrix.unitaryGroup n ℂ, U i b * star (U i d) ∂μ := by
          simp_rw [haar_entry_product_same_row μ _ a b d]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∫ U : Matrix.unitaryGroup n ℂ, ∑ i : n, U i b * star (U i d) ∂μ := by
          rw [integral_finset_sum _ (fun i _ => integrable_unitary_entry_product μ i b i d)]
        _ = if b = d then 1 else 0 := by
          simp only [unitary_column_sum, integral_const, measureReal_univ_eq_one, one_smul]
    by_cases hbd : b = d
    · simp only [hbd, and_self, ite_true] at hsum ⊢
      apply (mul_left_cancel₀ hcard)
      simpa only [mul_inv_cancel₀ hcard] using hsum
    · simp only [hbd, and_false, if_false] at hsum ⊢
      exact (mul_eq_zero.mp hsum).resolve_left hcard
  · rw [haar_entry_product_offdiag μ a b c d hac]
    simp [hac]

/-- The manuscript's actual rank-one effect N |u_U><u_U|, N=q⁴. -/
noncomputable def choiEffect {q : ℕ} (U : Gate q) :
    Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ :=
  (q : ℂ) ^ 4 • Matrix.vecMulVec
    (fun ab => choiVector U ab.1 ab.2) (star (fun ab => choiVector U ab.1 ab.2))

theorem choiEffect_entry {q : ℕ} (hq : 0 < q) (U : Gate q) (a b c d : Pair q) :
    choiEffect U (a, b) (c, d) = (q : ℂ) ^ 2 * (U c d * star (U a b)) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [choiEffect, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    choiVector, star_mul, star_star, star_inv₀, star_natCast, smul_eq_mul]
  field_simp

/-- Local Haar--Choi POVM completeness, proved entrywise from actual normalized
Haar invariance. No first-moment or POVM-completeness hypothesis is assumed. -/
theorem choiEffect_completeness {q : ℕ} (hq : 0 < q)
    [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] :
    (fun i j => ∫ U : Matrix.unitaryGroup (Pair q) ℂ, choiEffect U.val i j ∂μ) =
      (1 : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [choiEffect_entry hq, integral_const_mul, haar_entry_product]
  by_cases hac : a = c <;> by_cases hbd : b = d
  · subst c
    subst d
    simp [Pair, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]
    field_simp
  · simp [hac, hbd, Ne.symm hbd]
  · simp [hac, hbd, Ne.symm hac]
  · simp [hac, hbd, Ne.symm hac]

theorem choiEffect_posSemidef {q : ℕ} (U : Gate q) : (choiEffect U).PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (pow_nonneg (Nat.cast_nonneg q) 4)

/-- Every unitary gate's actual rank-one Choi effect has trace N=q⁴. -/
theorem choiEffect_trace {q : ℕ} (hq : 0 < q) (U : Gate q)
    (hU : U.conjTranspose * U = 1) : Matrix.trace (choiEffect U) = (q : ℂ) ^ 4 := by
  rw [choiEffect, Matrix.trace_smul, Matrix.trace_vecMulVec]
  have hnorm : (fun ab : Pair q × Pair q => choiVector U ab.1 ab.2) ⬝ᵥ
      star (fun ab : Pair q × Pair q => choiVector U ab.1 ab.2) = 1 := by
    rw [dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
      choiVector_normalized hq U hU, Complex.ofReal_one]
  rw [hnorm]
  simp only [smul_eq_mul, mul_one]

theorem choiEffect_entry_integrable {q : ℕ} (hq : 0 < q)
    [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
    (i j : Pair q × Pair q) :
    Integrable (fun U : Matrix.unitaryGroup (Pair q) ℂ => choiEffect U.val i j) μ := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  simpa only [choiEffect_entry hq] using
    (integrable_unitary_entry_product μ c d a b).const_mul ((q : ℂ) ^ 2)

/-- Completeness also holds in the exact density form needed by the local
measurement map: the integral of Tr(F(U)X) is Tr X for every complex X. -/
theorem choi_density_integral {q : ℕ} (hq : 0 < q)
    [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Pair q) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Pair q) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) :
    (∫ U : Matrix.unitaryGroup (Pair q) ℂ, Matrix.trace (choiEffect U.val * X) ∂μ) =
      Matrix.trace X := by
  have hi : ∀ i j, Integrable
      (fun U : Matrix.unitaryGroup (Pair q) ℂ => choiEffect U.val i j * X j i) μ :=
    fun i j => (choiEffect_entry_integrable hq μ i j).mul_const (X j i)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  simp only [integral_mul_const]
  have hc := choiEffect_completeness hq μ
  simp_rw [fun j => congrFun₂ hc i j]
  exact congrFun₂ (Matrix.one_mul X) i i

/-- The density is genuinely nonnegative for positive semidefinite input. -/
theorem choi_density_nonneg {q : ℕ} (U : Gate q)
    (X : Matrix (Pair q × Pair q) (Pair q × Pair q) ℂ) (hX : X.PosSemidef) :
    0 ≤ Matrix.trace (choiEffect U * X) := by
  rw [choiEffect, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg q) 4) (hX.2 _)

noncomputable def basisProjector {q : ℕ} (a : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal (fun z => if z = a then 1 else 0)

/-- Repeated computational-basis records are equal or have zero amplitude. -/
theorem basisProjector_mul {q : ℕ} (a b : Fin q) :
    basisProjector a * basisProjector b = if a = b then basisProjector a else 0 := by
  rw [basisProjector, basisProjector, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b <;> by_cases hia : i = a <;>
      simp [Matrix.diagonal, hab, hia]
  · by_cases hab : a = b <;> simp [Matrix.diagonal, hij, hab]

/-- Two elementary measurements separated by arbitrary operations on other
sites reduce to one retained label; inconsistent labels give the zero matrix. -/
theorem two_idle_measurements {q : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (a b : Fin q) (V : Matrix S S ℂ) :
    Matrix.kronecker (basisProjector a) (1 : Matrix S S ℂ) *
      Matrix.kronecker (1 : Matrix (Fin q) (Fin q) ℂ) V *
      Matrix.kronecker (basisProjector b) (1 : Matrix S S ℂ) =
        if a = b then Matrix.kronecker (basisProjector a) V else 0 := by
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul,
    ← Matrix.mul_kronecker_mul, mul_one, basisProjector_mul]
  split <;> simp_all

def elementaryMaskWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The effective measurement probability is computed from the actual two
independent elementary Bernoulli masks, not assumed as a new parameter. -/
theorem two_opportunity_probability (p : ℝ) :
    (∑ b : Bool × Bool, if b.1 || b.2 then
      elementaryMaskWeight p b.1 * elementaryMaskWeight p b.2 else 0) =
      1 - (1 - p) ^ 2 := by
  simp [Fintype.sum_prod_type, elementaryMaskWeight]
  ring

theorem two_opportunity_probability_le (p : ℝ) :
    (∑ b : Bool × Bool, if b.1 || b.2 then
      elementaryMaskWeight p b.1 * elementaryMaskWeight p b.2 else 0) ≤ 2 * p := by
  rw [two_opportunity_probability]
  nlinarith [sq_nonneg p]

end Research.HaarChoiCore
