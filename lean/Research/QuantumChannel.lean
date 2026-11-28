import Research.KrausAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Real.Sqrt

/-!
# Positive Kraus maps and normalized Bell-state fidelity

Finite complex matrices are used throughout. Positivity is mathlib's
`Matrix.PosSemidef`, and ancillary systems are actual Kronecker products.
The proofs below concern channel interpretation of the centered-Kraus
algebra, not a diamond-norm estimate or construction of a polar decoder.
-/

namespace Research.QuantumChannel

open scoped BigOperators Matrix ComplexOrder
open Kronecker

abbrev Mat (n : Type*) := Matrix n n ℂ

noncomputable def krausMap {κ n : Type*} [Fintype κ] [Fintype n]
    (B : κ → Mat n) (X : Mat n) : Mat n :=
  ∑ h, B h * X * (B h).conjTranspose

noncomputable def amplifyKraus {n : Type*} (a : ℕ) (B : Mat n) :
    Mat (Fin a × n) := (1 : Mat (Fin a)) ⊗ₖ B

noncomputable def amplifiedMap {κ n : Type*} [Fintype κ] [Fintype n]
    (a : ℕ) (B : κ → Mat n) (X : Mat (Fin a × n)) : Mat (Fin a × n) :=
  krausMap (fun h => amplifyKraus a (B h)) X

theorem krausMap_add {κ n : Type*} [Fintype κ] [Fintype n]
    (B : κ → Mat n) (X Y : Mat n) :
    krausMap B (X + Y) = krausMap B X + krausMap B Y := by
  simp only [krausMap, mul_add, add_mul, Finset.sum_add_distrib]

theorem krausMap_smul {κ n : Type*} [Fintype κ] [Fintype n]
    (B : κ → Mat n) (c : ℂ) (X : Mat n) :
    krausMap B (c • X) = c • krausMap B X := by
  simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Finite sums preserve actual positive semidefiniteness. -/
theorem posSemidef_sum {κ n : Type*} [Fintype n]
    (s : Finset κ) (A : κ → Mat n) (hA : ∀ h ∈ s, (A h).PosSemidef) :
    (∑ h ∈ s, A h).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Mat n).PosSemidef)
  | @insert h s hh ih =>
    rw [Finset.sum_insert hh]
    exact (hA h (Finset.mem_insert_self h s)).add
      (ih (fun k hk => hA k (Finset.mem_insert_of_mem hk)))

/-- No Hermitian or completeness hypothesis on the Kraus matrices is needed
for positivity preservation. -/
theorem krausMap_posSemidef {κ n : Type*} [Fintype κ] [Fintype n]
    (B : κ → Mat n) (X : Mat n) (hX : X.PosSemidef) :
    (krausMap B X).PosSemidef := by
  exact posSemidef_sum Finset.univ _ (fun h _ => hX.mul_mul_conjTranspose_same (B h))

/-- Positivity holds on every finite ancillary system, including entangled inputs. -/
theorem amplifiedMap_posSemidef {κ n : Type*} [Fintype κ] [Fintype n]
    (a : ℕ) (B : κ → Mat n) (X : Mat (Fin a × n)) (hX : X.PosSemidef) :
    (amplifiedMap a B X).PosSemidef := by
  exact krausMap_posSemidef _ X hX

/-- Kraus completeness gives trace preservation for every complex input matrix. -/
theorem krausMap_trace {κ n : Type*} [Fintype κ] [Fintype n] [DecidableEq n]
    (B : κ → Mat n) (hcomplete : ∑ h, (B h).conjTranspose * B h = 1)
    (X : Mat n) : Matrix.trace (krausMap B X) = Matrix.trace X := by
  unfold krausMap
  rw [Matrix.trace_sum]
  calc
    (∑ h, Matrix.trace (B h * X * (B h).conjTranspose)) =
        ∑ h, Matrix.trace (X * ((B h).conjTranspose * B h)) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = Matrix.trace (X * ∑ h, (B h).conjTranspose * B h) := by
      simp only [Finset.mul_sum, Matrix.trace_sum]
    _ = Matrix.trace X := by rw [hcomplete, mul_one]

/-- Ancillary amplification preserves Kraus completeness. -/
theorem amplified_completeness {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq n] (a : ℕ) (B : κ → Mat n)
    (hcomplete : ∑ h, (B h).conjTranspose * B h = 1) :
    (∑ h, (amplifyKraus a (B h)).conjTranspose * amplifyKraus a (B h)) = 1 := by
  simp only [amplifyKraus, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul]
  have hsum : (∑ h, (1 : Mat (Fin a)) ⊗ₖ ((B h).conjTranspose * B h)) =
      (1 : Mat (Fin a)) ⊗ₖ (∑ h, (B h).conjTranspose * B h) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [hsum, hcomplete, Matrix.one_kronecker_one]

/-- Every finite ancillary amplification is trace preserving under completeness. -/
theorem amplifiedMap_trace {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq n] (a : ℕ) (B : κ → Mat n)
    (hcomplete : ∑ h, (B h).conjTranspose * B h = 1)
    (X : Mat (Fin a × n)) : Matrix.trace (amplifiedMap a B X) = Matrix.trace X := by
  exact krausMap_trace _ (amplified_completeness a B hcomplete) X

/-- The amplified map acts as identity on the ancillary matrix factor.
This identifies its Kraus definition with the usual tensor amplification. -/
theorem amplifiedMap_on_kronecker {κ n : Type*} [Fintype κ] [Fintype n]
    (a : ℕ) (B : κ → Mat n) (A : Mat (Fin a)) (X : Mat n) :
    amplifiedMap a B (A ⊗ₖ X) = A ⊗ₖ krausMap B X := by
  simp only [amplifiedMap, krausMap, amplifyKraus, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]

/-- The square Gram matrix in the source is positive semidefinite when its
Kraus matrices are Hermitian. -/
theorem centered_gram_posSemidef {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Research.KrausAlgebra.Mat d)
    (hB : ∀ h, (B h).conjTranspose = B h) :
    (Research.KrausAlgebra.gram B).PosSemidef := by
  rw [Research.KrausAlgebra.gram_as_adjoint_squares B hB]
  exact posSemidef_sum Finset.univ _ (fun h _ =>
    Matrix.posSemidef_conjTranspose_mul_self (Research.KrausAlgebra.centered (B h)))

/-- The source's positive-Kraus hypotheses give a trace-preserving positive
map on every ancillary system. -/
theorem positive_kraus_amplification {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Research.KrausAlgebra.Mat d) (hB : ∀ h, (B h).PosSemidef)
    (hcomplete : ∑ h, B h ^ 2 = 1) (a : ℕ)
    (X : Mat (Fin a × Fin d)) (hX : X.PosSemidef) :
    (amplifiedMap a B X).PosSemidef ∧
      Matrix.trace (amplifiedMap a B X) = Matrix.trace X := by
  have hc : (∑ h, (B h).conjTranspose * B h) = 1 := by
    simpa only [fun h => (hB h).isHermitian.eq, ← pow_two] using hcomplete
  exact ⟨amplifiedMap_posSemidef a B X hX, amplifiedMap_trace a B hc X⟩

/-- Under Hermitian symmetry, the physical Kraus channel equals the sandwich
map from the previously checked noncommutative algebra. -/
theorem krausMap_eq_sandwich {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Research.KrausAlgebra.Mat d)
    (hB : ∀ h, (B h).conjTranspose = B h)
    (X : Research.KrausAlgebra.Mat d) :
    krausMap B X = Research.KrausAlgebra.sandwich B X := by
  simp only [krausMap, Research.KrausAlgebra.sandwich, hB]

noncomputable def bellVector (d : ℕ) : Fin d × Fin d → ℂ :=
  fun ij => if ij.1 = ij.2 then (Real.sqrt (d : ℝ) : ℂ)⁻¹ else 0

noncomputable def bellState (d : ℕ) : Mat (Fin d × Fin d) :=
  Matrix.vecMulVec (bellVector d) (star (bellVector d))

/-- Fidelity is defined by the actual Bell-vector overlap with the amplified
channel output, not by a stipulated trace formula. -/
noncomputable def entanglementFidelity {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Research.KrausAlgebra.Mat d) : ℂ :=
  star (bellVector d) ⬝ᵥ (amplifiedMap d B (bellState d) *ᵥ bellVector d)

theorem sqrt_dimension_sq (d : ℕ) :
    (Real.sqrt (d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
  have h := Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  exact_mod_cast h

theorem sqrt_dimension_ne_zero {d : ℕ} (hd : 0 < d) :
    (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 h))

theorem star_bellVector (d : ℕ) : star (bellVector d) = bellVector d := by
  funext ij
  by_cases h : ij.1 = ij.2 <;> simp [bellVector, h]

/-- The Bell vector has unit norm in every positive dimension. -/
theorem bellVector_normalized {d : ℕ} (hd : 0 < d) :
    star (bellVector d) ⬝ᵥ bellVector d = 1 := by
  rw [star_bellVector]
  have hs := sqrt_dimension_sq d
  have hn := sqrt_dimension_ne_zero hd
  simp [bellVector, dotProduct, Fintype.sum_prod_type, ← pow_two]
  field_simp
  exact hs.symm

theorem bellState_posSemidef (d : ℕ) : (bellState d).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem bellState_trace {d : ℕ} (hd : 0 < d) : Matrix.trace (bellState d) = 1 := by
  rw [bellState, Matrix.trace_vecMulVec, dotProduct_comm]
  exact bellVector_normalized hd

/-- Direct finite-coordinate calculation of the Bell amplitude. -/
theorem bell_amplitude {d : ℕ} (hd : 0 < d) (B : Research.KrausAlgebra.Mat d) :
    star (bellVector d) ⬝ᵥ (amplifyKraus d B *ᵥ bellVector d) =
      Research.KrausAlgebra.coefficient B := by
  rw [star_bellVector]
  have hs := sqrt_dimension_sq d
  have hn := sqrt_dimension_ne_zero hd
  simp [bellVector, amplifyKraus, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap, Matrix.one_apply, mul_ite, ite_mul,
    Research.KrausAlgebra.coefficient, Matrix.trace]
  field_simp
  rw [← hs]
  ring_nf
  rw [← Finset.sum_mul]
  field_simp

/-- A Kraus action on a pure-state outer product is another outer product. -/
theorem kraus_rankone {n : Type*} [Fintype n] (A : Mat n) (v : n → ℂ) :
    A * Matrix.vecMulVec v (star v) * A.conjTranspose =
      Matrix.vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- The overlap with an arbitrary Kraus-transformed pure state is the squared
modulus of the corresponding amplitude. -/
theorem rankone_overlap {n : Type*} [Fintype n] (A : Mat n) (v : n → ℂ) :
    star v ⬝ᵥ ((A * Matrix.vecMulVec v (star v) * A.conjTranspose) *ᵥ v) =
      star (star v ⬝ᵥ (A *ᵥ v)) * (star v ⬝ᵥ (A *ᵥ v)) := by
  rw [kraus_rankone, Matrix.vecMulVec_mulVec, dotProduct_smul]
  simp only [op_smul_eq_smul, smul_eq_mul]
  rw [← Matrix.star_dotProduct (A *ᵥ v) v]

/-- Derived Bell fidelity formula for arbitrary complex Kraus matrices. -/
theorem entanglementFidelity_formula {κ : Type*} [Fintype κ] {d : ℕ}
    (hd : 0 < d) (B : κ → Research.KrausAlgebra.Mat d) :
    entanglementFidelity B =
      ∑ h, star (Research.KrausAlgebra.coefficient (B h)) *
        Research.KrausAlgebra.coefficient (B h) := by
  unfold entanglementFidelity amplifiedMap krausMap bellState
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [rankone_overlap, bell_amplitude hd]

/-- The Bell overlap is the usual sum of squared trace moduli divided by d².
`Complex.normSq z` is |z|², so the right side is explicitly real. -/
theorem entanglementFidelity_trace_formula {κ : Type*} [Fintype κ] {d : ℕ}
    (hd : 0 < d) (B : κ → Research.KrausAlgebra.Mat d) :
    entanglementFidelity B =
      ((∑ h, Complex.normSq (Matrix.trace (B h)) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [entanglementFidelity_formula hd, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Complex.star_def]
  rw [← Complex.normSq_eq_conj_mul_self]
  simp only [Research.KrausAlgebra.coefficient, Complex.normSq_div,
    Complex.normSq_natCast, pow_two]

/-- The actual Bell output overlap is nonnegative by matrix positivity. -/
theorem entanglementFidelity_nonneg {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Research.KrausAlgebra.Mat d) : 0 ≤ entanglementFidelity B := by
  exact (amplifiedMap_posSemidef d B (bellState d)
    (bellState_posSemidef d)).2 (bellVector d)

/-- In the Hermitian case the physical fidelity is exactly the scalar sum
used in the centered-Kraus algebra. -/
theorem entanglementFidelity_eq_coefficientSquares {κ : Type*} [Fintype κ] {d : ℕ}
    (hd : 0 < d) (B : κ → Research.KrausAlgebra.Mat d)
    (hB : ∀ h, (B h).conjTranspose = B h) :
    entanglementFidelity B = Research.KrausAlgebra.coefficientSquares B := by
  rw [entanglementFidelity_formula hd]
  unfold Research.KrausAlgebra.coefficientSquares
  apply Finset.sum_congr rfl
  intro h _
  rw [Research.KrausAlgebra.coefficient_star (B h) (hB h), pow_two]

/-- The previously checked trace budget now uses actual Bell fidelity. -/
theorem centered_gram_trace_fidelity {κ : Type*} [Fintype κ] {d : ℕ}
    (hd : 0 < d) (B : κ → Research.KrausAlgebra.Mat d)
    (hB : ∀ h, (B h).conjTranspose = B h)
    (hcomplete : ∑ h, B h ^ 2 = 1) :
    Matrix.trace (Research.KrausAlgebra.gram B) = (d : ℂ) *
      (1 - entanglementFidelity B) := by
  rw [entanglementFidelity_eq_coefficientSquares hd B hB]
  exact Research.KrausAlgebra.gram_trace hd B hcomplete

/-- A self-adjoint complete Kraus family gives the source's centered identity
for genuine completely positive maps. -/
theorem centered_channel_identity {κ : Type*} [Fintype κ] {d : ℕ}
    (B : κ → Research.KrausAlgebra.Mat d)
    (hB : ∀ h, (B h).conjTranspose = B h)
    (hcomplete : ∑ h, B h ^ 2 = 1) (X : Research.KrausAlgebra.Mat d) :
    krausMap B X - X = krausMap (fun h => Research.KrausAlgebra.centered (B h)) X -
      (1 / 2 : ℂ) • (Research.KrausAlgebra.gram B * X +
        X * Research.KrausAlgebra.gram B) := by
  rw [krausMap_eq_sandwich B hB,
    krausMap_eq_sandwich _ (fun h =>
      Research.KrausAlgebra.centered_conjTranspose (B h) (hB h))]
  exact Research.KrausAlgebra.centered_channel_identity B hcomplete X

end Research.QuantumChannel
