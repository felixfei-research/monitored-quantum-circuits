import Research.QuantumCutCore
import Research.BrickworkGeometry

/-!
# Original edge product and explicit endpoint coordinates

Each physical edge endpoint has its own finite tensor index. The following
equivalence separates selected retained endpoints, selected traced endpoints,
and both classes of remaining endpoints. The product state is evaluated in
these coordinates and its factorization is then proved from the original
edge product, rather than assumed as an input density-matrix identity.
-/

namespace Research.QuantumGraphResource

open scoped BigOperators Matrix ComplexOrder
open Research.QuantumCutCore Research.HaarChoiCore
open Kronecker

theorem hsSq_reindex_rect {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (e : A ≃ C) (f : B ≃ D) (X : Matrix C D ℂ) :
    hsSq (X.submatrix e f) = hsSq X := by
  unfold hsSq Research.BornConservation.bornWeight
  apply Fintype.sum_equiv e
  intro i
  exact f.sum_comp (fun j => Complex.normSq (X (e i) j))

theorem hsSq_reindex {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (X : Mat B) : hsSq (X.submatrix e e) = hsSq X := by
  unfold hsSq Research.BornConservation.bornWeight
  apply Fintype.sum_equiv e
  intro i
  exact e.sum_comp (fun j => Complex.normSq (X (e i) j))

variable {E : Type} [Fintype E] [DecidableEq E]

abbrev Selected (S : E → Prop) := {e : E // S e}
abbrev RestEnd (S : E → Prop) := {z : E × Bool // ¬ S z.1}
abbrev Retained (S : E → Prop) (R : E × Bool → Prop) := {z : RestEnd S // R z.val}
abbrev Traced (S : E → Prop) (R : E × Bool → Prop) := {z : RestEnd S // ¬ R z.val}

def restAssignment {q : ℕ} (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred R] (x : Retained S R → Fin q) (y : Traced S R → Fin q)
    (z : RestEnd S) : Fin q :=
  if h : R z.val then x ⟨z, h⟩ else y ⟨z, h⟩

def assemble {q : ℕ} (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R]
    (x : (Selected S → Fin q) × (Retained S R → Fin q))
    (y : (Selected S → Fin q) × (Traced S R → Fin q)) (z : E × Bool) : Fin q :=
  if h : S z.1 then
    if z.2 then y.1 ⟨z.1, h⟩ else x.1 ⟨z.1, h⟩
  else restAssignment S R x.2 y.2 ⟨z, h⟩

def splitEndpoints {q : ℕ} (S : E → Prop) (R : E × Bool → Prop)
    (z : E × Bool → Fin q) :
    ((Selected S → Fin q) × (Retained S R → Fin q)) ×
      ((Selected S → Fin q) × (Traced S R → Fin q)) :=
  ((fun e => z (e.val, false), fun e => z e.val.val),
    (fun e => z (e.val, true), fun e => z e.val.val))

/-- A genuine bijection of all endpoint configurations, with no dimension
comparison or matrix factorization premise. -/
def endpointEquiv {q : ℕ} (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R] :
    (E × Bool → Fin q) ≃
      ((Selected S → Fin q) × (Retained S R → Fin q)) ×
        ((Selected S → Fin q) × (Traced S R → Fin q)) where
  toFun := splitEndpoints S R
  invFun z := assemble S R z.1 z.2
  left_inv z := by
    funext e
    rcases e with ⟨e, b⟩
    cases b <;> by_cases hs : S e <;>
      simp [assemble, splitEndpoints, hs, restAssignment]
  right_inv z := by
    rcases z with ⟨⟨x, r⟩, ⟨y, t⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · funext e
        simp [splitEndpoints, assemble, e.property]
      · funext e
        simp [splitEndpoints, assemble, e.val.property, restAssignment, e.property]
    · apply Prod.ext
      · funext e
        simp [splitEndpoints, assemble, e.property]
      · funext e
        simp [splitEndpoints, assemble, e.val.property, restAssignment, e.property]

noncomputable def productEdgeAmplitude {q : ℕ} (labels : E → Option (Fin q))
    (z : E × Bool → Fin q) : ℂ :=
  ∏ e, edgeCoeff (labels e) (z (e, false)) (z (e, true))

def endpointPairEquiv {q : ℕ} :
    (E × Bool → Fin q) ≃ ((E → Fin q) × (E → Fin q)) where
  toFun z := (fun e => z (e, false), fun e => z (e, true))
  invFun z e := if e.2 then z.2 e.1 else z.1 e.1
  left_inv z := by
    funext e
    rcases e with ⟨e, b⟩
    cases b <;> rfl
  right_inv z := by
    rcases z with ⟨x, y⟩
    rfl

/-- Normalization of the original full product-edge vector, including its
actual Bell factors and retained measurement labels. -/
theorem productEdgeAmplitude_mass {q : ℕ} (hq : 0 < q)
    (labels : E → Option (Fin q)) :
    (∑ z : E × Bool → Fin q, Complex.normSq (productEdgeAmplitude labels z)) = 1 := by
  calc
    _ = ∑ z : (E → Fin q) × (E → Fin q),
        Complex.normSq (productEdgeAmplitude labels (endpointPairEquiv.symm z)) :=
      (endpointPairEquiv.symm.sum_comp
        (fun z => Complex.normSq (productEdgeAmplitude labels z))).symm
    _ = hsSq (cutAmplitude labels) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = 1 := cutAmplitude_mass hq labels

noncomputable def remainingCoefficients {q : ℕ} (labels : E → Option (Fin q))
    (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R] :
    Matrix (Retained S R → Fin q) (Traced S R → Fin q) ℂ :=
  fun x y => ∏ e : {e : E // ¬ S e},
    edgeCoeff (labels e.val)
      (restAssignment S R x y ⟨(e.val, false), e.property⟩)
      (restAssignment S R x y ⟨(e.val, true), e.property⟩)

noncomputable def regroupedCoefficients {q : ℕ} (labels : E → Option (Fin q))
    (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R] :
    Matrix ((Selected S → Fin q) × (Retained S R → Fin q))
      ((Selected S → Fin q) × (Traced S R → Fin q)) ℂ :=
  fun x y => productEdgeAmplitude labels ((endpointEquiv S R).symm (x, y))

/-- The protected factorization is derived by evaluating the original pure
edge product in the explicit endpoint coordinates. The internal factor is
also explicitly constructed as the remaining edge product. -/
theorem regroupedCoefficients_factorization {q : ℕ} (labels : E → Option (Fin q))
    (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R] :
    regroupedCoefficients labels S R =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (remainingCoefficients labels S R) := by
  ext x y
  change (∏ e, edgeCoeff (labels e) (assemble S R x y (e, false))
      (assemble S R x y (e, true))) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype S]
  simp only [resourceCoefficients, cutAmplitude, edgeMatrix]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    simp [assemble, e.property]
  · apply Finset.prod_congr rfl
    intro e _
    simp [assemble, e.property]

/-- The retained matrix index is identified with exactly the retained
physical endpoints, once the selected edges have the correct orientation. -/
def retainedEquiv {q : ℕ} (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R]
    (hS : ∀ e, S e → R (e, false) ∧ ¬ R (e, true)) :
    ((Selected S → Fin q) × (Retained S R → Fin q)) ≃ ({z : E × Bool // R z} → Fin q) where
  toFun x z := if hs : S z.val.1 then x.1 ⟨z.val.1, hs⟩
    else x.2 ⟨⟨z.val, hs⟩, z.property⟩
  invFun z := (fun e => z ⟨(e.val, false), (hS e.val e.property).1⟩,
    fun e => z ⟨e.val.val, e.property⟩)
  left_inv x := by
    apply Prod.ext
    · funext e
      simp [e.property]
    · funext e
      simp [e.val.property]
  right_inv z := by
    funext e
    rcases e with ⟨⟨e, b⟩, hr⟩
    by_cases hs : S e
    · cases b
      · simp [hs]
      · exact False.elim ((hS e hs).2 hr)
    · simp [hs]

/-- The counterpart for the actual traced endpoint Hilbert space. -/
def tracedEquiv {q : ℕ} (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R]
    (hS : ∀ e, S e → R (e, false) ∧ ¬ R (e, true)) :
    ((Selected S → Fin q) × (Traced S R → Fin q)) ≃ ({z : E × Bool // ¬ R z} → Fin q) where
  toFun x z := if hs : S z.val.1 then x.1 ⟨z.val.1, hs⟩
    else x.2 ⟨⟨z.val, hs⟩, z.property⟩
  invFun z := (fun e => z ⟨(e.val, true), (hS e.val e.property).2⟩,
    fun e => z ⟨e.val.val, e.property⟩)
  left_inv x := by
    apply Prod.ext
    · funext e
      simp [e.property]
    · funext e
      simp [e.val.property]
  right_inv z := by
    funext e
    rcases e with ⟨⟨e, b⟩, hr⟩
    by_cases hs : S e
    · cases b
      · exact False.elim (hr (hS e hs).1)
      · simp [hs]
    · simp [hs]

noncomputable def internalFreeContraction {q : ℕ} {J : Type} [Fintype J]
    (F : J → Prop) [DecidablePred F] (K : ({j : J // F j} → Fin q) → ℂ) :
    Matrix ({j : J // ¬ F j} → Fin q) (J → Fin q) ℂ := by
  classical
  exact fun x y => if x = (fun j => y j.val) then K (fun j => y j.val) else 0

/-- A rank-one measurement on the free endpoint factors, explicitly leaving
every nonfree endpoint unchanged. It is defined by its actual coefficient
delta and covector, before any tensor-factor identity is invoked. -/
noncomputable def freeContraction {q : ℕ} {C J : Type} [Fintype C] [Fintype J]
    (F : J → Prop) [DecidablePred F] (K : ({j : J // F j} → Fin q) → ℂ) :
    Matrix ((C → Fin q) × ({j : J // ¬ F j} → Fin q))
      ((C → Fin q) × (J → Fin q)) ℂ := by
  classical
  exact fun x y => if x = (y.1, fun j => y.2 j.val) then K (fun j => y.2 j.val) else 0

theorem freeContraction_factorization {q : ℕ} {C J : Type} [Fintype C] [Fintype J]
    [DecidableEq C] (F : J → Prop) [DecidablePred F]
    (K : ({j : J // F j} → Fin q) → ℂ) :
    freeContraction (C := C) F K =
      (1 : Mat (C → Fin q)) ⊗ₖ internalFreeContraction F K := by
  classical
  ext x y
  rcases x with ⟨xc, xr⟩
  rcases y with ⟨yc, yr⟩
  change (if (xc, xr) = (yc, fun j => yr j.val) then K (fun j => yr j.val) else 0) =
    (if xc = yc then 1 else 0) *
      (if xr = (fun j => yr j.val) then K (fun j => yr j.val) else 0)
  simp only [Prod.mk.injEq]
  by_cases hc : xc = yc <;> by_cases hr : xr = (fun j => yr j.val) <;>
    simp [hc, hr]

theorem edgeCoeff_symmetric {q : ℕ} (m : Option (Fin q)) (a b : Fin q) :
    edgeCoeff m a b = edgeCoeff m b a := by
  cases m <;> simp [edgeCoeff, eq_comm, and_comm]

def flipEndpoint (o : E → Bool) (z : E × Bool) : E × Bool :=
  (z.1, if o z.1 then !z.2 else z.2)

omit [Fintype E] [DecidableEq E] in
theorem flipEndpoint_involutive (o : E → Bool) : Function.Involutive (flipEndpoint o) := by
  rintro ⟨e, b⟩
  cases ho : o e <;> simp [flipEndpoint, ho]

def orientConfigEquiv {q : ℕ} (o : E → Bool) :
    (E × Bool → Fin q) ≃ (E × Bool → Fin q) where
  toFun z := z ∘ flipEndpoint o
  invFun z := z ∘ flipEndpoint o
  left_inv z := by
    funext e
    exact congrArg z (flipEndpoint_involutive o e)
  right_inv z := by
    funext e
    exact congrArg z (flipEndpoint_involutive o e)

omit [DecidableEq E] in
theorem productEdgeAmplitude_orientation {q : ℕ} (labels : E → Option (Fin q))
    (o : E → Bool) (z : E × Bool → Fin q) :
    productEdgeAmplitude labels (z ∘ flipEndpoint o) = productEdgeAmplitude labels z := by
  apply Finset.prod_congr rfl
  intro e _
  cases ho : o e
  · simp [Function.comp_apply, flipEndpoint, ho]
  · simpa [Function.comp_apply, flipEndpoint, ho] using
      edgeCoeff_symmetric (labels e) (z (e, true)) (z (e, false))

noncomputable def orientedCoefficients {q : ℕ} (labels : E → Option (Fin q))
    (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R]
    (o : E → Bool) :
    Matrix ((Selected S → Fin q) × (Retained S R → Fin q))
      ((Selected S → Fin q) × (Traced S R → Fin q)) ℂ :=
  fun x y => productEdgeAmplitude labels
    ((orientConfigEquiv o).symm ((endpointEquiv S R).symm (x, y)))

theorem orientedCoefficients_factorization {q : ℕ} (labels : E → Option (Fin q))
    (S : E → Prop) (R : E × Bool → Prop) [DecidablePred S] [DecidablePred R]
    (o : E → Bool) :
    orientedCoefficients labels S R o =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (remainingCoefficients labels S R) := by
  calc
    _ = regroupedCoefficients labels S R := by
      ext x y
      change productEdgeAmplitude labels
        (((endpointEquiv S R).symm (x, y)) ∘ flipEndpoint o) =
          productEdgeAmplitude labels ((endpointEquiv S R).symm (x, y))
      exact productEdgeAmplitude_orientation labels o ((endpointEquiv S R).symm (x, y))
    _ = _ := regroupedCoefficients_factorization labels S R

theorem orientedCoefficients_mass {q : ℕ} (hq : 0 < q)
    (labels : E → Option (Fin q)) (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (o : E → Bool) :
    hsSq (orientedCoefficients labels S R o) = 1 := by
  let f := fun z : ((Selected S → Fin q) × (Retained S R → Fin q)) ×
      ((Selected S → Fin q) × (Traced S R → Fin q)) =>
    Complex.normSq (productEdgeAmplitude labels
      ((orientConfigEquiv o).symm ((endpointEquiv S R).symm z)))
  change (∑ r, ∑ c, f (r, c)) = 1
  rw [← Fintype.sum_prod_type]
  calc
    _ = ∑ z : E × Bool → Fin q,
        Complex.normSq (productEdgeAmplitude labels ((orientConfigEquiv o).symm z)) :=
      (endpointEquiv S R).symm.sum_comp _
    _ = ∑ z : E × Bool → Fin q, Complex.normSq (productEdgeAmplitude labels z) :=
      (orientConfigEquiv (q := q) o).symm.sum_comp
        (fun z => Complex.normSq (productEdgeAmplitude labels z))
    _ = 1 := productEdgeAmplitude_mass hq labels

theorem remainingCoefficients_mass {q : ℕ} (hq : 0 < q)
    (labels : E → Option (Fin q)) (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R] :
    hsSq (remainingCoefficients labels S R) = 1 := by
  have h := orientedCoefficients_mass hq labels S R (fun _ => false)
  rwa [orientedCoefficients_factorization, resourceCoefficients_mass hq] at h

def endpointVertex {V : Type*} (ends : E → V × V) (z : E × Bool) : V :=
  if z.2 then (ends z.1).2 else (ends z.1).1

def cutOrientation {V : Type*} (ends : E → V × V) (σ : V → Bool) (e : E) : Bool :=
  σ (ends e).1

def retainedRegion {V : Type*} (ends : E → V × V) (σ : V → Bool) (z : E × Bool) : Prop :=
  σ (endpointVertex ends (flipEndpoint (cutOrientation ends σ) z)) = false

omit [Fintype E] [DecidableEq E] in
/-- Any genuinely mixed graph edge is oriented with its minus endpoint
retained and its plus endpoint traced. This links the coordinate split to
the actual spin assignment. -/
theorem mixed_edge_orientation {V : Type*} (ends : E → V × V) (σ : V → Bool)
    (e : E) (he : Research.TemporalCore.mixed ends σ e) :
    retainedRegion ends σ (e, false) ∧ ¬ retainedRegion ends σ (e, true) := by
  unfold Research.TemporalCore.mixed at he
  cases h₁ : σ (ends e).1 <;> cases h₂ : σ (ends e).2 <;>
    simp_all [retainedRegion, endpointVertex, flipEndpoint, cutOrientation]

/-- Instantiation on the paper's actual arbitrary-size physical brick-wall
edge set, including its reference bonds and idle/final wire intervals. -/
theorem brickwork_realCut_orientation {L T : ℕ}
    (σ : Research.BrickworkGeometry.Vertex L T → Bool)
    (e : Research.BrickworkGeometry.RealEdge L T)
    (he : e ∈ Research.BrickworkGeometry.realCut σ) :
    retainedRegion Research.BrickworkGeometry.edgeEnds σ (e, false) ∧
      ¬ retainedRegion Research.BrickworkGeometry.edgeEnds σ (e, true) := by
  apply mixed_edge_orientation
  classical
  simpa [Research.BrickworkGeometry.realCut] using he

/-- A free vertex is one with no selected interface edge incident to it. -/
def freeVertex {V : Type*} (ends : E → V × V) (S : E → Prop) (v : V) : Prop :=
  ∀ e, S e → v ≠ (ends e).1 ∧ v ≠ (ends e).2

omit [Fintype E] [DecidableEq E] in
theorem free_vertex_endpoint_is_internal {V : Type*} (ends : E → V × V)
    (S : E → Prop) (z : E × Bool) (hf : freeVertex ends S (endpointVertex ends z)) :
    ¬ S z.1 := by
  intro hs
  have h := hf z.1 hs
  rcases z with ⟨e, b⟩
  cases b
  · exact h.1 rfl
  · exact h.2 rfl

/-- Conditioning the actual original edge product by a free-factor rank-one
instrument. Both the internal coefficient matrix and the tensor identity of
the free operation are derived; neither is a hypothesis. -/
theorem original_free_conditional_purity {q : ℕ} (hq : 0 < q)
    (labels : E → Option (Fin q)) (S : E → Prop) (R : E × Bool → Prop)
    [DecidablePred S] [DecidablePred R] (o : E → Bool)
    (F : Retained S R → Prop) [DecidablePred F]
    (K : ({j : Retained S R // F j} → Fin q) → ℂ)
    (hBorn : hsSq (freeContraction (C := Selected S) F K *
      orientedCoefficients labels S R o) ≠ 0) :
    hsSq (normalizedGram (freeContraction (C := Selected S) F K *
      orientedCoefficients labels S R o)) ≤
      (q : ℝ)⁻¹ ^ survivingCutCount (fun e : Selected S => labels e.val) := by
  classical
  have hfact : freeContraction (C := Selected S) F K * orientedCoefficients labels S R o =
      resourceCoefficients (fun e : Selected S => labels e.val)
        (internalFreeContraction F K * remainingCoefficients labels S R) := by
    rw [freeContraction_factorization, orientedCoefficients_factorization,
      protected_kraus_action]
  have hi : hsSq (internalFreeContraction F K * remainingCoefficients labels S R) ≠ 0 := by
    rwa [hfact, resourceCoefficients_mass hq] at hBorn
  rw [hfact]
  exact protected_conditional_purity hq _ _ hi

end Research.QuantumGraphResource
