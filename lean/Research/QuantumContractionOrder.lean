import Research.QuantumCylinderNetwork
import Research.QuantumFreeBorn
import Research.QuantumGateMeasure

/-!
# Coefficient formulas for the actual local contractions

These formulas identify the recursive Haar maps used in the norm bound with
finite tensor contractions. They retain the actual Choi covectors and the
actual centered Choi effects, rather than postulating map identities.
-/

namespace Research.QuantumContractionOrder

open scoped BigOperators Matrix
open Research.HaarChoiCore Research.QuantumCutCore Research.QuantumTensorization
open Research.QuantumFreeBorn Research.QuantumCylinderNetwork

def terminalEquiv (H A : Type) : (k : ℕ) → Register H PUnit k × A ≃ Register H A k
  | 0 => Equiv.punitProd A
  | k + 1 => (Equiv.prodAssoc H (Register H PUnit k) A).trans
      (Equiv.prodCongr (Equiv.refl H) (terminalEquiv H A k))

variable {q : ℕ}

noncomputable def braKernel (k : ℕ)
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) k)
    (x : Register (Pair q × Pair q) PUnit k) : ℂ :=
  match k with
  | 0 => 1
  | k + 1 => choiBra U.1.val x.1.1 x.1.2 * braKernel k U.2 x.2

/-- Exact coefficient expansion of all physical free Choi contractions. -/
theorem freeOutput_coefficients {A D : Type}
    (k : ℕ) (χ : Matrix (Register (Pair q × Pair q) A k) D ℂ)
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) k) (a : A) (d : D) :
    freeOutput k χ U a d =
      ∑ x : Register (Pair q × Pair q) PUnit k,
        braKernel k U x * χ (terminalEquiv (Pair q × Pair q) A k (x, a)) d := by
  induction k with
  | zero => simp [freeOutput, braKernel, terminalEquiv, Register]
  | succ k ih =>
    rw [freeOutput, ih]
    conv_rhs =>
      dsimp only [Register, registerFintype]
      rw [Fintype.sum_prod_type]
    simp only [braAction, braValue, braKernel, Register,
      terminalEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro x _
    ring

section Effects

variable {H A Ω : Type} [Fintype H] [Fintype A]

noncomputable def dualEffect (E : Ω → Mat H) (X : Mat H) (ω : Ω) : ℂ :=
  Matrix.trace (E ω * X)

theorem dualEffect_entry (E : Ω → Mat H) (X : Mat H) (ω : Ω) :
    dualEffect E X ω = ∑ x, ∑ y, E ω y x * X x y := by
  unfold dualEffect Matrix.trace
  exact Finset.sum_comm

noncomputable def effectKernel (E : Ω → Mat H) (k : ℕ) (ω : Samples Ω k)
    (x y : Register H PUnit k) : ℂ :=
  match k with
  | 0 => 1
  | k + 1 => E ω.1 x.1 y.1 * effectKernel E k ω.2 x.2 y.2

omit [Fintype A] in
/-- The recursive spectator action is exactly contraction by the tensor
product effect kernel. -/
theorem tensorOutput_coefficients (E : Ω → Mat H) (k : ℕ)
    (X : Mat (Register H A k)) (ω : Samples Ω k) (a b : A) :
    tensorOutput (dualEffect E) k X ω a b =
      ∑ x : Register H PUnit k, ∑ y : Register H PUnit k,
        effectKernel E k ω y x *
          X (terminalEquiv H A k (x, a)) (terminalEquiv H A k (y, b)) := by
  induction k with
  | zero => simp [tensorOutput, effectKernel, terminalEquiv, Register]
  | succ k ih =>
    rw [tensorOutput, ih]
    simp only [applyScalarMap, dualEffect_entry, matrixBlock, effectKernel, Register,
      Fintype.sum_prod_type, terminalEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro y _
    ring

end Effects

theorem dualEffect_centeredChoi (X : Mat (Pair q × Pair q))
    (U : Matrix.unitaryGroup (Pair q) ℂ) :
    dualEffect (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false) X U =
      Research.ChoiHilbertNorm.centeredChoi X U := by
  simp [dualEffect, spinEffect, Research.ChoiHilbertNorm.centeredChoi,
    Matrix.sub_mul, Matrix.trace_sub]

theorem actual_centered_tensor_coefficients {A : Type} [Fintype A]
    (k : ℕ) (X : Mat (Register (Pair q × Pair q) A k))
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) k) (a b : A) :
    tensorOutput Research.ChoiHilbertNorm.centeredChoi k X U a b =
      ∑ x : Register (Pair q × Pair q) PUnit k,
        ∑ y : Register (Pair q × Pair q) PUnit k,
          effectKernel (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false) k U y x *
            X (terminalEquiv (Pair q × Pair q) A k (x, a))
              (terminalEquiv (Pair q × Pair q) A k (y, b)) := by
  have h : dualEffect (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false) =
      Research.ChoiHilbertNorm.centeredChoi := by
    funext Z V
    exact dualEffect_centeredChoi Z V
  simpa only [h] using tensorOutput_coefficients
    (fun V : Matrix.unitaryGroup (Pair q) ℂ => spinEffect V false) k X U a b

section EnumeratedProducts

open Research.QuantumGateMeasure Research.QuantumVertexRegister

variable {Ω H : Type} [MeasurableSpace Ω]

theorem samples_inverse_zero (k : ℕ) (ω : Samples Ω (k + 1)) :
    (piSamples Ω (k + 1)).symm ω 0 = ω.1 := by
  rcases ω with ⟨x, U⟩
  simp only [piSamples_symm_succ, Fin.cons_zero]

theorem samples_inverse_succ (k : ℕ) (ω : Samples Ω (k + 1)) (i : Fin k) :
    (piSamples Ω (k + 1)).symm ω i.succ = (piSamples Ω k).symm ω.2 i := by
  rcases ω with ⟨x, U⟩
  simp only [piSamples_symm_succ, Fin.cons_succ]

theorem register_coordinates_zero (k : ℕ) (x : Register H PUnit (k + 1)) :
    (registerPiEquiv H PUnit (k + 1) x).1 0 = x.1 := by
  simp [registerPiEquiv, Fin.consEquiv, Equiv.prodCongr_apply, Prod.map_apply]
  rfl

theorem register_coordinates_succ (k : ℕ) (x : Register H PUnit (k + 1)) (i : Fin k) :
    (registerPiEquiv H PUnit (k + 1) x).1 i.succ = (registerPiEquiv H PUnit k x.2).1 i := by
  simp [registerPiEquiv, Fin.consEquiv, Equiv.prodCongr_apply, Prod.map_apply]
  rfl

theorem effectKernel_fin_product (E : Ω → Mat H) (k : ℕ) (ω : Samples Ω k)
    (x y : Register H PUnit k) :
    effectKernel E k ω x y =
      ∏ i : Fin k, E ((piSamples Ω k).symm ω i)
        ((registerPiEquiv H PUnit k x).1 i) ((registerPiEquiv H PUnit k y).1 i) := by
  induction k with
  | zero => simp [effectKernel]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp only [samples_inverse_zero, samples_inverse_succ,
      register_coordinates_zero, register_coordinates_succ]
    rw [← ih]
    rfl

variable [MeasurableSpace (Matrix.unitaryGroup (Pair q) ℂ)]

theorem braKernel_fin_product (k : ℕ)
    (U : Samples (Matrix.unitaryGroup (Pair q) ℂ) k)
    (x : Register (Pair q × Pair q) PUnit k) :
    braKernel k U x =
      ∏ i : Fin k, choiBra (((piSamples (Matrix.unitaryGroup (Pair q) ℂ) k).symm U) i).val
        (((registerPiEquiv (Pair q × Pair q) PUnit k x).1 i).1)
        (((registerPiEquiv (Pair q × Pair q) PUnit k x).1 i).2) := by
  induction k with
  | zero => simp [braKernel]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp only [samples_inverse_zero, samples_inverse_succ,
      register_coordinates_zero, register_coordinates_succ]
    rw [← ih]
    rfl

theorem registerGate_coordinates (G : Type) [Fintype G] (H A : Type)
    (x : Register H A (Fintype.card G)) (g : G) :
    (registerGateEquiv H A G x).1 g =
      (registerPiEquiv H A (Fintype.card G) x).1 (Fintype.equivFin G g) := rfl

theorem effectKernel_gate_product (G : Type) [Fintype G]
    (E : Ω → Mat H) (U : G → Ω)
    (x y : Register H PUnit (Fintype.card G)) :
    effectKernel E (Fintype.card G) (gateSamples G U) x y =
      ∏ g : G, E (U g) ((registerGateEquiv H PUnit G x).1 g)
        ((registerGateEquiv H PUnit G y).1 g) := by
  rw [effectKernel_fin_product]
  symm
  apply Fintype.prod_equiv (Fintype.equivFin G)
  intro g
  rw [← gateSamples_inverse_apply]
  simp only [MeasurableEquiv.symm_apply_apply, registerGate_coordinates]

theorem braKernel_gate_product (G : Type) [Fintype G]
    (U : G → Matrix.unitaryGroup (Pair q) ℂ)
    (x : Register (Pair q × Pair q) PUnit (Fintype.card G)) :
    braKernel (Fintype.card G) (gateSamples G U) x =
      ∏ g : G, choiBra (U g).val ((registerGateEquiv (Pair q × Pair q) PUnit G x).1 g).1
        ((registerGateEquiv (Pair q × Pair q) PUnit G x).1 g).2 := by
  rw [braKernel_fin_product]
  symm
  apply Fintype.prod_equiv (Fintype.equivFin G)
  intro g
  rw [← gateSamples_inverse_apply]
  simp only [MeasurableEquiv.symm_apply_apply, registerGate_coordinates]

noncomputable def registerOnlyEquiv (H G : Type) [Fintype G] :
    Register H PUnit (Fintype.card G) ≃ (G → H) :=
  (registerGateEquiv H PUnit G).trans (Equiv.prodPUnit _)

theorem registerPi_terminal (H A : Type) (k : ℕ) (x : Register H PUnit k) (a : A) :
    registerPiEquiv H A k (terminalEquiv H A k (x, a)) =
      ((registerPiEquiv H PUnit k x).1, a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (@Fin.cons k (fun _ : Fin (k + 1) => H) x.1
        (registerPiEquiv H A k (terminalEquiv H A k (x.2, a))).1,
      (registerPiEquiv H A k (terminalEquiv H A k (x.2, a))).2) =
        (@Fin.cons k (fun _ : Fin (k + 1) => H) x.1 (registerPiEquiv H PUnit k x.2).1, a)
    rw [ih]

theorem terminal_registerGate (H A G : Type) [Fintype G]
    (x : Register H PUnit (Fintype.card G)) (a : A) :
    terminalEquiv H A (Fintype.card G) (x, a) =
      (registerGateEquiv H A G).symm (registerOnlyEquiv H G x, a) := by
  apply (registerGateEquiv H A G).injective
  rw [Equiv.apply_symm_apply]
  change (Equiv.prodCongr _ _)
    (registerPiEquiv H A (Fintype.card G) (terminalEquiv H A (Fintype.card G) (x, a))) = _
  rw [registerPi_terminal]
  rfl

theorem freeOutput_indexed {A D G : Type} [Fintype G] [DecidableEq G]
    (χ : Matrix (Register (Pair q × Pair q) A (Fintype.card G)) D ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) (a : A) (d : D) :
    freeOutput (Fintype.card G) χ (gateSamples G U) a d =
      ∑ x : G → Pair q × Pair q,
        (∏ g, choiBra (U g).val (x g).1 (x g).2) *
          χ ((registerGateEquiv (Pair q × Pair q) A G).symm (x, a)) d := by
  rw [freeOutput_coefficients]
  apply Fintype.sum_equiv (registerOnlyEquiv (Pair q × Pair q) G)
  intro x
  rw [braKernel_gate_product, terminal_registerGate]
  rfl

theorem tensorOutput_indexed {A G : Type} [Fintype H] [Fintype G] [DecidableEq G]
    (E : Ω → Mat H) (X : Mat (Register H A (Fintype.card G)))
    (U : G → Ω) (a b : A) :
    tensorOutput (dualEffect E) (Fintype.card G) X (gateSamples G U) a b =
      ∑ x : G → H, ∑ y : G → H,
        (∏ g, E (U g) (y g) (x g)) *
          X ((registerGateEquiv H A G).symm (x, a))
            ((registerGateEquiv H A G).symm (y, b)) := by
  rw [tensorOutput_coefficients]
  apply Fintype.sum_equiv (registerOnlyEquiv H G)
  intro x
  apply Fintype.sum_equiv (registerOnlyEquiv H G)
  intro y
  rw [effectKernel_gate_product, terminal_registerGate, terminal_registerGate]
  rfl

end EnumeratedProducts

end Research.QuantumContractionOrder
