import Research.QuantumGraphResource

/-!
# The physical product-input spatial resource

A time-zero reference stub is replaced by a pure auxiliary reference ket
and the prescribed normalized local input vector on the gate port. Every
nonreference wire keeps its actual Bell or retained-measurement coefficient.
This is a product-input resource, rather than a retained Bell reference.
-/

namespace Research.QuantumSpatialResource

attribute [local instance] Classical.propDecidable

open scoped BigOperators Matrix ComplexOrder
open Research.HaarChoiCore Research.QuantumCutCore Research.QuantumGraphResource
open Research.BrickworkGeometry Research.BrickworkMasks Kronecker

variable {n T q : ℕ}

local instance realEdgeDecEq : DecidableEq (RealEdge (2 * n) T) := by infer_instance
local instance endpointDecEq : DecidableEq (RealEdge (2 * n) T × Bool) := by infer_instance
local instance restEndpointDecEq (S : RealEdge (2 * n) T → Prop) :
    DecidableEq (RestEnd S) := by infer_instance
local instance retainedEndpointDecEq (S : RealEdge (2 * n) T → Prop)
    (R : RealEdge (2 * n) T × Bool → Prop) : DecidableEq (Retained S R) := by infer_instance
local instance tracedEndpointDecEq (S : RealEdge (2 * n) T → Prop)
    (R : RealEdge (2 * n) T × Bool → Prop) : DecidableEq (Traced S R) := by infer_instance

noncomputable def initialCoefficient (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (i : Fin (2 * n)) (a b : Fin q) : ℂ :=
  if a = ⟨0, hq⟩ then α i b else 0

noncomputable def spatialEdgeCoefficient (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (e : RealEdge (2 * n) T) (a b : Fin q) : ℂ :=
  if spatialEdge e then edgeCoeff (labels e) a b else initialCoefficient hq α (edgeSite e) a b

/-- Reference stubs carry exactly the prescribed local input, with a
separate pure auxiliary reference coordinate. -/
theorem spatialEdgeCoefficient_reference (hT : 0 < T) (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (i : Fin (2 * n)) (a b : Fin q) :
    spatialEdgeCoefficient hq α labels
      (.inl ⟨(⟨0, hT⟩, i), Or.inl rfl⟩) a b = if a = ⟨0, hq⟩ then α i b else 0 := by
  simp [spatialEdgeCoefficient, spatialEdge, edgeSite, initialCoefficient]

theorem spatialEdgeCoefficient_nonreference (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (e : RealEdge (2 * n) T) (he : spatialEdge e) (a b : Fin q) :
    spatialEdgeCoefficient hq α labels e a b = edgeCoeff (labels e) a b := by
  simp [spatialEdgeCoefficient, he]

theorem initialCoefficient_mass (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1) (i : Fin (2 * n)) :
    hsSq (initialCoefficient hq α i) = 1 := by
  simpa [hsSq, Research.BornConservation.bornWeight, initialCoefficient, apply_ite]
    using hα i

theorem spatialEdgeCoefficient_mass (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (labels : RealEdge (2 * n) T → Option (Fin q)) (e : RealEdge (2 * n) T) :
    hsSq (spatialEdgeCoefficient hq α labels e) = 1 := by
  by_cases he : spatialEdge e
  · simpa [hsSq, Research.BornConservation.bornWeight, spatialEdgeCoefficient, he] using edgeCoeff_normalized hq (labels e)
  · simpa [hsSq, Research.BornConservation.bornWeight, spatialEdgeCoefficient, he] using initialCoefficient_mass hq α hα (edgeSite e)

noncomputable def productAmplitude (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (z : RealEdge (2 * n) T × Bool → Fin q) : ℂ :=
  ∏ e, spatialEdgeCoefficient hq α labels e (z (e, false)) (z (e, true))

/-- Normalization follows from the actual Bell/measurement factors and
normalized local input vectors, without an abstract density-matrix premise. -/
theorem productAmplitude_mass (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (labels : RealEdge (2 * n) T → Option (Fin q)) :
    (∑ z : RealEdge (2 * n) T × Bool → Fin q, Complex.normSq (productAmplitude hq α labels z)) = 1 := by
  calc
    _ = ∑ z : (RealEdge (2 * n) T → Fin q) × (RealEdge (2 * n) T → Fin q),
        Complex.normSq (productAmplitude hq α labels (endpointPairEquiv.symm z)) :=
      (endpointPairEquiv.symm.sum_comp (fun z => Complex.normSq (productAmplitude hq α labels z))).symm
    _ = hsSq (edgeTensor (spatialEdgeCoefficient hq α labels)) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∏ e, hsSq (spatialEdgeCoefficient hq α labels e) := edgeTensor_hsSq _
    _ = 1 := by simp_rw [spatialEdgeCoefficient_mass hq α hα labels]; simp

/-- Reference stubs need no orientation reversal. All potential cut wires
are symmetric Bell or measured-product factors. -/
noncomputable def spatialOrientation (σ : Vertex (2 * n) T → Bool) (e : RealEdge (2 * n) T) : Bool :=
  if spatialEdge e then cutOrientation edgeEnds σ e else false

theorem productAmplitude_orientation (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (o : RealEdge (2 * n) T → Bool) (ho : ∀ e, ¬ spatialEdge e → o e = false)
    (z : RealEdge (2 * n) T × Bool → Fin q) :
    productAmplitude hq α labels (z ∘ flipEndpoint o) = productAmplitude hq α labels z := by
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : spatialEdge e
  · cases ho' : o e
    · simp [Function.comp_apply, flipEndpoint, ho']
    · simp only [Function.comp_apply, flipEndpoint, ho', Bool.not_false, Bool.not_true,
        if_true, spatialEdgeCoefficient, if_pos he]
      exact edgeCoeff_symmetric (labels e) _ _
  · simp [Function.comp_apply, flipEndpoint, ho e he]

noncomputable def remainingCoefficients (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] :
    Matrix (Retained S R → Fin q) (Traced S R → Fin q) ℂ :=
  fun x y => ∏ e : {e : RealEdge (2 * n) T // ¬ S e},
    spatialEdgeCoefficient hq α labels e.val
      (restAssignment S R x y ⟨(e.val, false), e.property⟩)
      (restAssignment S R x y ⟨(e.val, true), e.property⟩)

noncomputable def regroupedCoefficients (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] :
    Matrix ((Selected S → Fin q) × (Retained S R → Fin q))
      ((Selected S → Fin q) × (Traced S R → Fin q)) ℂ :=
  fun x y => productAmplitude hq α labels ((endpointEquiv S R).symm (x, y))

/-- The protected Bell/product cut factor is derived from the original
spatial product-input resource. Selected edges exclude reference stubs. -/
theorem regroupedCoefficients_factorization (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (hS : ∀ e, S e → spatialEdge e) :
    regroupedCoefficients hq α labels S R =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (remainingCoefficients hq α labels S R) := by
  ext x y
  change (∏ e, spatialEdgeCoefficient hq α labels e (assemble S R x y (e, false))
      (assemble S R x y (e, true))) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype S]
  simp only [resourceCoefficients, cutAmplitude, edgeMatrix]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    simp [spatialEdgeCoefficient, hS e.val e.property, assemble, e.property]
  · apply Finset.prod_congr rfl
    intro e _
    simp [assemble, e.property]

noncomputable def orientedCoefficients (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (o : RealEdge (2 * n) T → Bool) :
    Matrix ((Selected S → Fin q) × (Retained S R → Fin q))
      ((Selected S → Fin q) × (Traced S R → Fin q)) ℂ :=
  fun x y => productAmplitude hq α labels
    ((orientConfigEquiv o).symm ((endpointEquiv S R).symm (x, y)))

theorem orientedCoefficients_factorization (hq : 0 < q)
    (α : Fin (2 * n) → Fin q → ℂ) (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (hS : ∀ e, S e → spatialEdge e)
    (o : RealEdge (2 * n) T → Bool) (ho : ∀ e, ¬ spatialEdge e → o e = false) :
    orientedCoefficients hq α labels S R o =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (remainingCoefficients hq α labels S R) := by
  calc
    _ = regroupedCoefficients hq α labels S R := by
      ext x y
      exact productAmplitude_orientation hq α labels o ho ((endpointEquiv S R).symm (x, y))
    _ = _ := regroupedCoefficients_factorization hq α labels S R hS

theorem orientedCoefficients_mass (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (o : RealEdge (2 * n) T → Bool) :
    hsSq (orientedCoefficients hq α labels S R o) = 1 := by
  let f := fun z : ((Selected S → Fin q) × (Retained S R → Fin q)) ×
      ((Selected S → Fin q) × (Traced S R → Fin q)) =>
    Complex.normSq (productAmplitude hq α labels
      ((orientConfigEquiv o).symm ((endpointEquiv S R).symm z)))
  change (∑ r, ∑ c, f (r, c)) = 1
  rw [← Fintype.sum_prod_type]
  calc
    _ = ∑ z : RealEdge (2 * n) T × Bool → Fin q,
        Complex.normSq (productAmplitude hq α labels ((orientConfigEquiv o).symm z)) :=
      (endpointEquiv S R).symm.sum_comp _
    _ = ∑ z : RealEdge (2 * n) T × Bool → Fin q, Complex.normSq (productAmplitude hq α labels z) :=
      (orientConfigEquiv (q := q) o).symm.sum_comp
        (fun z => Complex.normSq (productAmplitude hq α labels z))
    _ = 1 := productAmplitude_mass hq α hα labels

theorem remainingCoefficients_mass (hq : 0 < q) (α : Fin (2 * n) → Fin q → ℂ)
    (hα : ∀ i, ∑ a, Complex.normSq (α i a) = 1)
    (labels : RealEdge (2 * n) T → Option (Fin q))
    (S : RealEdge (2 * n) T → Prop) (R : RealEdge (2 * n) T × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (hS : ∀ e, S e → spatialEdge e) :
    hsSq (remainingCoefficients hq α labels S R) = 1 := by
  have h := orientedCoefficients_mass hq α hα labels S R (fun _ => false)
  rwa [orientedCoefficients_factorization hq α labels S R hS _ (fun _ _ => rfl),
    resourceCoefficients_mass hq] at h

end Research.QuantumSpatialResource
