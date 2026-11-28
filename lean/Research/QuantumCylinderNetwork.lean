import Research.QuantumVertexRegister
import Research.TemporalCore
import Research.HaarCompression

/-!
# Concrete matrix-valued cylinder recombination

The multilinear map below is the finite coefficient contraction of a pure
edge resource. Its local arguments are actual effect matrices. The free-spin
identity is instantiated with the real Choi effect and its centered part;
no abstract multilinear map is supplied by the caller.
-/

namespace Research.QuantumCylinderNetwork

open scoped BigOperators Matrix ComplexOrder
open Research.QuantumCutCore Research.HaarChoiCore Research.QuantumVertexRegister
open Research.QuantumGraphResource Research.BrickworkGeometry

variable {G A B H : Type} [Fintype G] [Fintype A] [Fintype B] [Fintype H]
variable [DecidableEq G]

def matrixEntry (i j : H) : Mat H →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def entryProduct (x y : G → H) :
    MultilinearMap ℂ (fun _ : G => Mat H) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ G ℂ).compLinearMap (fun g => matrixEntry (y g) (x g))

noncomputable def contractionMultilinear (Ψ : A → B → (G → H) → ℂ) :
    MultilinearMap ℂ (fun _ : G => Mat H) (Mat A) :=
  MultilinearMap.pi (fun r => MultilinearMap.pi (fun s =>
    ∑ b : B, ∑ x : G → H, ∑ y : G → H,
      (Ψ r b x * star (Ψ s b y)) • entryProduct x y))

omit [Fintype A] in
/-- Every entry is the actual partial trace against the tensor product of
local effect matrices, with the physical ket/bra index order. -/
theorem contractionMultilinear_apply (Ψ : A → B → (G → H) → ℂ)
    (E : G → Mat H) (r s : A) :
    contractionMultilinear Ψ E r s =
      ∑ b : B, ∑ x : G → H, ∑ y : G → H,
        Ψ r b x * star (Ψ s b y) * ∏ g, E g (y g) (x g) := by
  simp [contractionMultilinear, MultilinearMap.pi, entryProduct,
    MultilinearMap.compLinearMap_apply, matrixEntry]
  rfl

variable {q : ℕ}

noncomputable def spinEffect (U : Matrix.unitaryGroup (Pair q) ℂ) (b : Bool) :
    Mat (Pair q × Pair q) := if b then 1 else choiEffect U.val - 1

theorem spinEffect_recombine (U : Matrix.unitaryGroup (Pair q) ℂ) :
    spinEffect U false + spinEffect U true = choiEffect U.val := sub_add_cancel _ _

omit [Fintype A] in
/-- The exact cylinder identity for the concrete quantum network. Marked
negative gates retain Θ, marked positive gates retain trace, and every free
gate becomes its actual physical Choi measurement. -/
theorem actual_cylinder_recombination
    (Ψ : A → B → (G → Pair q × Pair q) → ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) (S : Finset G) (σ : G → Bool) :
    (∑ τ ∈ Research.TemporalCore.spinCylinder S σ,
      contractionMultilinear Ψ (fun g => spinEffect (U g) (τ g))) =
      contractionMultilinear Ψ (fun g => if g ∈ S then spinEffect (U g) (σ g)
        else choiEffect (U g).val) := by
  simpa only [spinEffect_recombine] using
    Research.TemporalCore.cylinder_multilinear_recombination
      (contractionMultilinear Ψ) (fun g b => spinEffect (U g) b) S σ

noncomputable def physicalCoefficient
    (Ψ : A → B → (G → Pair q × Pair q) → ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) : Matrix A B ℂ :=
  fun r b => ∑ x : G → Pair q × Pair q, Ψ r b x * ∏ g, choiBra (U g).val (x g).1 (x g).2

theorem choiEffect_eq_bra_product (hq : 0 < q)
    (U : Matrix.unitaryGroup (Pair q) ℂ) (x y : Pair q × Pair q) :
    choiEffect U.val y x = choiBra U.val x.1 x.2 * star (choiBra U.val y.1 y.2) := by
  simp only [choiEffect_entry hq, choiBra_eq hq, star_mul, star_natCast]
  ring

omit [Fintype A] in
/-- The all-physical effect contraction equals the Born Gram matrix of the
actual product of Choi covectors applied to the original pure coefficients. -/
theorem physical_contraction_eq_gram (hq : 0 < q)
    (Ψ : A → B → (G → Pair q × Pair q) → ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) :
    contractionMultilinear Ψ (fun g => choiEffect (U g).val) =
      physicalCoefficient Ψ U * (physicalCoefficient Ψ U).conjTranspose := by
  ext r s
  rw [contractionMultilinear_apply]
  simp only [physicalCoefficient, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_prod, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [choiEffect_eq_bra_product hq, Finset.prod_mul_distrib]
  ring

omit [Fintype A] in
theorem contraction_isHermitian (Ψ : A → B → (G → H) → ℂ)
    (E : G → Mat H) (hE : ∀ g, (E g).IsHermitian) :
    (contractionMultilinear Ψ E).IsHermitian := by
  have he : ∀ g x y, star (E g x y) = E g y x := fun g x y =>
    congrArg (fun X : Mat H => X y x) (hE g).eq
  apply Matrix.ext
  intro r s
  simp only [Matrix.conjTranspose_apply, contractionMultilinear_apply,
    star_sum, star_mul, star_star, star_prod, he]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem spinEffect_isHermitian (U : Matrix.unitaryGroup (Pair q) ℂ) (b : Bool) :
    (spinEffect U b).IsHermitian := by
  cases b
  · exact (choiEffect_posSemidef U.val).isHermitian.sub Matrix.isHermitian_one
  · exact Matrix.isHermitian_one

section Compression

variable {D : Type} [Fintype D] [DecidableEq A] [DecidableEq D]

noncomputable def compressionLinear (P : Matrix D A ℂ) (V : Matrix.unitaryGroup A ℂ) :
    Mat A →ₗ[ℂ] Mat D where
  toFun X := Research.HaarCompression.haarCompression P X V
  map_add' X Y := by
    simp only [Research.HaarCompression.haarCompression, Research.HaarCompression.compressed,
      Research.HaarCompression.conjugated,
      Matrix.mul_add, Matrix.add_mul]
    ext i j
    by_cases hij : i = j <;>
      simp [Research.QuantumHSCompression.tracelessPart, hij] <;> ring
  map_smul' c X := by
    simp only [Research.HaarCompression.haarCompression, Research.HaarCompression.compressed,
      Research.HaarCompression.conjugated,
      Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    by_cases hij : i = j <;>
      simp [Research.QuantumHSCompression.tracelessPart, hij] <;> ring

/-- Cylinder recombination remains exact after the actual normalized Haar
reference compression, with the operator sum on the outside. -/
theorem compressed_cylinder_recombination
    (Ψ : A → B → (G → Pair q × Pair q) → ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) (S : Finset G) (σ : G → Bool)
    (P : Matrix D A ℂ) (V : Matrix.unitaryGroup A ℂ) :
    (∑ τ ∈ Research.TemporalCore.spinCylinder S σ,
      Research.HaarCompression.haarCompression P
        (contractionMultilinear Ψ (fun g => spinEffect (U g) (τ g))) V) =
      Research.HaarCompression.haarCompression P
        (contractionMultilinear Ψ (fun g => if g ∈ S then spinEffect (U g) (σ g)
          else choiEffect (U g).val)) V := by
  have h := congrArg (compressionLinear P V) (actual_cylinder_recombination Ψ U S σ)
  simpa only [map_sum, compressionLinear, LinearMap.coe_mk, AddHom.coe_mk] using h

end Compression

/-- The pure coefficient tensor is the original physical edge product in
the actual canonical vertex order, not an independently supplied state. -/
noncomputable def graphCoefficient {n T q : ℕ} (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (r b : Fin (2 * n) → Fin q) (x : GateIndex n T → Pair q × Pair q) : ℂ :=
  productEdgeAmplitude labels ((fullVertexConfigurationEquiv hT).symm ((r, b), x))

theorem original_graph_cylinder_recombination {n T q : ℕ} (hT : 0 < T)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (U : GateIndex n T → Matrix.unitaryGroup (Pair q) ℂ)
    (S : Finset (GateIndex n T)) (σ : GateIndex n T → Bool) :
    (∑ τ ∈ Research.TemporalCore.spinCylinder S σ,
      contractionMultilinear (graphCoefficient hT labels) (fun g => spinEffect (U g) (τ g))) =
      contractionMultilinear (graphCoefficient hT labels)
        (fun g => if g ∈ S then spinEffect (U g) (σ g) else choiEffect (U g).val) :=
  actual_cylinder_recombination (graphCoefficient hT labels) U S σ

end Research.QuantumCylinderNetwork
