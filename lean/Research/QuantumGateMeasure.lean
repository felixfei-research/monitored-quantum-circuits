import Research.QuantumVertexRegister
import Research.HaarBornMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The same independent gate law in vertex and tensor-register coordinates

Finite gate arrays, recursively nested Samples, and the free/marked/traced
partition below are related by measure-preserving measurable equivalences.
The enumeration agrees with the register basis used in the quantum bound.
-/

namespace Research.QuantumGateMeasure

open scoped ENNReal
open MeasureTheory Research.QuantumTensorization
open Research.QuantumVertexRegister

variable {Ω : Type} [MeasurableSpace Ω]

def piSamples (Ω : Type) [MeasurableSpace Ω] :
    (k : ℕ) → (Fin k → Ω) ≃ᵐ Samples Ω k
  | 0 => by
      change (Fin 0 → Ω) ≃ᵐ PUnit
      exact MeasurableEquiv.ofUniqueOfUnique _ _
  | k + 1 =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ω) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ω) (piSamples Ω k))

@[simp] theorem piSamples_symm_succ (k : ℕ) (x : Ω) (U : Samples Ω k) :
    (piSamples Ω (k + 1)).symm (x, U) = Fin.cons x ((piSamples Ω k).symm U) := by
  change @Fin.insertNth k (fun _ => Ω) 0 x ((piSamples Ω k).symm U) = _
  exact Fin.insertNth_zero' _ _

@[simp] theorem piSamples_succ (k : ℕ) (U : Fin (k + 1) → Ω) :
    piSamples Ω (k + 1) U = (U 0, piSamples Ω k (fun i => U i.succ)) := by
  change (U 0, piSamples Ω k (fun i => U ((0 : Fin (k + 1)).succAbove i))) = _
  simp

theorem piSamples_preserving (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (piSamples Ω k) (Measure.pi (fun _ : Fin k => μ))
      (sampleMeasure μ k) := by
  induction k with
  | zero =>
    refine ⟨(piSamples Ω 0).measurable, ?_⟩
    rw [Measure.pi_of_empty, Measure.map_dirac (piSamples Ω 0).measurable]
    rfl
  | succ k ih =>
    exact ((MeasurePreserving.id μ).prod ih).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0)

noncomputable def gateSamples (G : Type) [Fintype G] :
    (G → Ω) ≃ᵐ Samples Ω (Fintype.card G) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card G) => Ω)
    (Fintype.equivFin G)).trans (piSamples Ω (Fintype.card G))

theorem gateSamples_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Type) [Fintype G] :
    MeasurePreserving (gateSamples (Ω := Ω) G) (Measure.pi (fun _ : G => μ))
      (sampleMeasure μ (Fintype.card G)) := by
  exact (piSamples_preserving μ _).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card G) => μ) (Fintype.equivFin G))

theorem gateSamples_inverse_apply (G : Type) [Fintype G]
    (U : Samples Ω (Fintype.card G)) (g : G) :
    (gateSamples G).symm U g = (piSamples Ω (Fintype.card G)).symm U (Fintype.equivFin G g) := by
  rfl

variable {G : Type} [Fintype G]

abbrev Free (M N : G → Prop) := {g : G // N g ∧ ¬ M g}
abbrev Marked (M : G → Prop) := {g : G // M g}
abbrev Traced (N : G → Prop) := {g : G // ¬ N g}

def partitionEquiv (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) : G ≃ Free M N ⊕ (Marked M ⊕ Traced N) where
  toFun g := if hm : M g then .inr (.inl ⟨g, hm⟩)
    else if hn : N g then .inl ⟨g, hn, hm⟩ else .inr (.inr ⟨g, hn⟩)
  invFun x := match x with
    | .inl g => g.val
    | .inr (.inl g) => g.val
    | .inr (.inr g) => g.val
  left_inv g := by
    by_cases hm : M g <;> by_cases hn : N g <;> simp [hm, hn]
  right_inv x := by
    rcases x with g | (g | g)
    · simp [g.property.1, g.property.2]
    · simp [g.property]
    · have hm : ¬ M g.val := fun hm => g.property (hMN g.val hm)
      simp [g.property, hm]

noncomputable def splitGateSamples (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) :
    (G → Ω) ≃ᵐ Samples Ω (Fintype.card (Free M N)) ×
      (Samples Ω (Fintype.card (Marked M)) × Samples Ω (Fintype.card (Traced N))) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => Ω)
    (partitionEquiv M N hMN)).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => Ω)).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Free M N → Ω))
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Marked M ⊕ Traced N => Ω))).trans
        (MeasurableEquiv.prodCongr (gateSamples (Free M N))
          (MeasurableEquiv.prodCongr (gateSamples (Marked M)) (gateSamples (Traced N))))))

@[simp] theorem splitGateSamples_free (M N : G → Prop)
    [DecidablePred M] [DecidablePred N] (hMN : ∀ g, M g → N g) (U : G → Ω) :
    (splitGateSamples M N hMN U).1 =
      gateSamples (Free M N) (fun g => U g.val) := by
  change gateSamples (Free M N) (fun g =>
    MeasurableEquiv.piCongrLeft (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => Ω)
      (partitionEquiv M N hMN) U (.inl g)) = _
  congr 1
  funext g
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, partitionEquiv]

@[simp] theorem splitGateSamples_marked (M N : G → Prop)
    [DecidablePred M] [DecidablePred N] (hMN : ∀ g, M g → N g) (U : G → Ω) :
    (splitGateSamples M N hMN U).2.1 =
      gateSamples (Marked M) (fun g => U g.val) := by
  change gateSamples (Marked M) (fun g =>
    MeasurableEquiv.piCongrLeft (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => Ω)
      (partitionEquiv M N hMN) U (.inr (.inl g))) = _
  congr 1
  funext g
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, partitionEquiv]

@[simp] theorem splitGateSamples_traced (M N : G → Prop)
    [DecidablePred M] [DecidablePred N] (hMN : ∀ g, M g → N g) (U : G → Ω) :
    (splitGateSamples M N hMN U).2.2 =
      gateSamples (Traced N) (fun g => U g.val) := by
  change gateSamples (Traced N) (fun g =>
    MeasurableEquiv.piCongrLeft (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => Ω)
      (partitionEquiv M N hMN) U (.inr (.inr g))) = _
  congr 1
  funext g
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply, partitionEquiv]

/-- The actual free, marked, and traced gate samples have the independent
product law in precisely the register enumeration used by the norm proof. -/
theorem splitGateSamples_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) :
    MeasurePreserving (splitGateSamples (Ω := Ω) M N hMN)
      (Measure.pi (fun _ : G => μ))
      ((sampleMeasure μ (Fintype.card (Free M N))).prod
        ((sampleMeasure μ (Fintype.card (Marked M))).prod
          (sampleMeasure μ (Fintype.card (Traced N))))) := by
  have h₁ := measurePreserving_piCongrLeft
    (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => μ) (partitionEquiv M N hMN)
  have h₂ := measurePreserving_sumPiEquivProdPi
    (fun _ : Free M N ⊕ (Marked M ⊕ Traced N) => μ)
  have h₃ := (MeasurePreserving.id (Measure.pi (fun _ : Free M N => μ))).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : Marked M ⊕ Traced N => μ))
  have h₄ := (gateSamples_preserving μ (Free M N)).prod
    ((gateSamples_preserving μ (Marked M)).prod (gateSamples_preserving μ (Traced N)))
  exact h₄.comp (h₃.comp (h₂.comp h₁))

noncomputable def freeMarkedGateSamples (M N : G → Prop)
    [DecidablePred M] [DecidablePred N] (hMN : ∀ g, M g → N g) (U : G → Ω) :
    Samples Ω (Fintype.card (Free M N)) × Samples Ω (Fintype.card (Marked M)) :=
  ((splitGateSamples M N hMN U).1, (splitGateSamples M N hMN U).2.1)

/-- The remaining traced gate variables integrate to one. The projected
sample law is exactly the independent free/marked product measure. -/
theorem freeMarkedGateSamples_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) :
    MeasurePreserving (freeMarkedGateSamples (Ω := Ω) M N hMN)
      (Measure.pi (fun _ : G => μ))
      ((sampleMeasure μ (Fintype.card (Free M N))).prod
        (sampleMeasure μ (Fintype.card (Marked M)))) := by
  have hproj := (MeasurePreserving.id (sampleMeasure μ (Fintype.card (Free M N)))).prod
    (measurePreserving_fst (μ := sampleMeasure μ (Fintype.card (Marked M)))
      (ν := sampleMeasure μ (Fintype.card (Traced N))))
  exact hproj.comp (splitGateSamples_preserving μ M N hMN)

variable {Λ : Type} [MeasurableSpace Λ]

noncomputable def gateCompressionCoordinates (M N : G → Prop)
    [DecidablePred M] [DecidablePred N] (hMN : ∀ g, M g → N g)
    (z : (G → Ω) × Λ) :
    Samples Ω (Fintype.card (Free M N)) ×
      (Samples Ω (Fintype.card (Marked M)) × Λ) :=
  ((freeMarkedGateSamples M N hMN z.1).1,
    ((freeMarkedGateSamples M N hMN z.1).2, z.2))

/-- Independent reference compression is preserved by exactly the same
gate partition. This is the product order used by the multi-interface
quantum norm estimate. -/
theorem gateCompressionCoordinates_preserving (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Λ) [IsProbabilityMeasure ν]
    (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g) :
    MeasurePreserving (gateCompressionCoordinates (Ω := Ω) (Λ := Λ) M N hMN)
      ((Measure.pi (fun _ : G => μ)).prod ν)
      ((sampleMeasure μ (Fintype.card (Free M N))).prod
        ((sampleMeasure μ (Fintype.card (Marked M))).prod ν)) := by
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((freeMarkedGateSamples_preserving μ M N hMN).prod (MeasurePreserving.id ν))

theorem lintegral_gateCompressionCoordinates (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Λ) [IsProbabilityMeasure ν]
    (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g)
    (f : Samples Ω (Fintype.card (Free M N)) ×
      (Samples Ω (Fintype.card (Marked M)) × Λ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (gateCompressionCoordinates M N hMN z)
      ∂(Measure.pi (fun _ : G => μ)).prod ν) =
      ∫⁻ U, ∫⁻ ω, f (U, ω) ∂(sampleMeasure μ (Fintype.card (Marked M))).prod ν
        ∂sampleMeasure μ (Fintype.card (Free M N)) := by
  rw [(gateCompressionCoordinates_preserving μ ν M N hMN).lintegral_comp hf]
  exact lintegral_prod _ hf.aemeasurable

theorem integral_gateCompressionCoordinates (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Λ) [IsProbabilityMeasure ν]
    (M N : G → Prop) [DecidablePred M] [DecidablePred N]
    (hMN : ∀ g, M g → N g)
    (f : Samples Ω (Fintype.card (Free M N)) ×
      (Samples Ω (Fintype.card (Marked M)) × Λ) → ℝ)
    (hf : Integrable f ((sampleMeasure μ (Fintype.card (Free M N))).prod
      ((sampleMeasure μ (Fintype.card (Marked M))).prod ν))) :
    (∫ z, f (gateCompressionCoordinates M N hMN z)
      ∂(Measure.pi (fun _ : G => μ)).prod ν) =
      ∫ U, ∫ ω, f (U, ω) ∂(sampleMeasure μ (Fintype.card (Marked M))).prod ν
        ∂sampleMeasure μ (Fintype.card (Free M N)) := by
  have hmap := gateCompressionCoordinates_preserving μ ν M N hMN
  have hfm : AEStronglyMeasurable f
      (Measure.map (gateCompressionCoordinates M N hMN)
        ((Measure.pi (fun _ : G => μ)).prod ν)) := by
    rw [hmap.map_eq]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ v, f v ∂(sampleMeasure μ (Fintype.card (Free M N))).prod
        ((sampleMeasure μ (Fintype.card (Marked M))).prod ν) := by
      rw [← hmap.map_eq]
      exact (integral_map hmap.measurable.aemeasurable hfm).symm
    _ = _ := integral_prod _ hf

end Research.QuantumGateMeasure
