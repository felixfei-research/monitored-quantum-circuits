import Research.QuantumCylinderNetwork
import Research.QuantumGateMeasure

/-!
# Exact contraction after tracing and measuring a gate partition

This is a coefficient identity for the original finite pure tensor. The
traced gates carry the identity, the free gates carry their actual rank-one
Choi effects, and the remaining gates retain their centered effects.
-/

namespace Research.QuantumPartitionContraction

open scoped BigOperators Matrix
open Research.QuantumCutCore Research.QuantumGateMeasure Research.QuantumCylinderNetwork
open Research.HaarChoiCore

variable {G A B H : Type} [Fintype G] [Fintype A] [Fintype B] [Fintype H]
variable [DecidableEq G] [DecidableEq H]
variable (M N : G → Prop) [DecidablePred M] [DecidablePred N]

def joinConfig (z : (Free M N → H) × ((Marked M → H) × (Traced N → H))) (g : G) : H :=
  if hm : M g then z.2.1 ⟨g, hm⟩
  else if hn : N g then z.1 ⟨g, hn, hm⟩ else z.2.2 ⟨g, hn⟩

def splitConfig (hMN : ∀ g, M g → N g) :
    (G → H) ≃ (Free M N → H) × ((Marked M → H) × (Traced N → H)) where
  toFun x := (fun g => x g.val, (fun g => x g.val, fun g => x g.val))
  invFun := joinConfig M N
  left_inv x := by
    funext g
    simp only [joinConfig]
    split_ifs <;> rfl
  right_inv z := by
    rcases z with ⟨f, m, p⟩
    apply Prod.ext
    · funext g
      simp [joinConfig, g.property.1, g.property.2]
    · apply Prod.ext
      · funext g
        simp [joinConfig, g.property]
      · funext g
        have hm : ¬ M g.val := fun hm => g.property (hMN g.val hm)
        simp [joinConfig, g.property, hm]

omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
@[simp] theorem joinConfig_free
    (z : (Free M N → H) × ((Marked M → H) × (Traced N → H))) (g : Free M N) :
    joinConfig M N z g.val = z.1 g := by simp [joinConfig, g.property.1, g.property.2]

omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
@[simp] theorem joinConfig_marked
    (z : (Free M N → H) × ((Marked M → H) × (Traced N → H))) (g : Marked M) :
    joinConfig M N z g.val = z.2.1 g := by simp [joinConfig, g.property]

omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] in
@[simp] theorem joinConfig_traced (hMN : ∀ g, M g → N g)
    (z : (Free M N → H) × ((Marked M → H) × (Traced N → H))) (g : Traced N) :
    joinConfig M N z g.val = z.2.2 g := by
  have hm : ¬ M g.val := fun hm => g.property (hMN g.val hm)
  simp [joinConfig, g.property, hm]

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq G] [DecidableEq H] in
theorem prod_partition (hMN : ∀ g, M g → N g) (f : G → ℂ) :
    (∏ g, f g) = (∏ g : Free M N, f g.val) *
      ((∏ g : Marked M, f g.val) * (∏ g : Traced N, f g.val)) := by
  calc
    _ = ∏ g : Free M N ⊕ (Marked M ⊕ Traced N), f ((partitionEquiv M N hMN).symm g) :=
      ((partitionEquiv M N hMN).symm.prod_comp f).symm
    _ = _ := by rw [Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl

noncomputable def partitionEffect (D : Marked M → Mat H) (v : Free M N → H → ℂ)
    (g : G) : Mat H :=
  if hm : M g then D ⟨g, hm⟩
  else if hn : N g then (fun i j => v ⟨g, hn, hm⟩ j * star (v ⟨g, hn, hm⟩ i)) else 1

noncomputable def braProduct (v : Free M N → H → ℂ) (x : Free M N → H) : ℂ :=
  ∏ g, v g (x g)

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq G] in
theorem traced_identity_product (x y : Traced N → H) :
    (∏ g : Traced N, (1 : Mat H) (y g) (x g)) = if y = x then 1 else 0 := by
  classical
  by_cases h : y = x
  · subst y
    simp
  · rw [if_neg h]
    obtain ⟨g, hg⟩ : ∃ g, y g ≠ x g := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    simp [hg]

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq G] in
theorem effectProduct_split (hMN : ∀ g, M g → N g)
    (D : Marked M → Mat H) (v : Free M N → H → ℂ)
    (x y : (Free M N → H) × ((Marked M → H) × (Traced N → H))) :
    (∏ g, partitionEffect M N D v g (joinConfig M N y g) (joinConfig M N x g)) =
      braProduct M N v x.1 * star (braProduct M N v y.1) *
        (∏ g : Marked M, D g (y.2.1 g) (x.2.1 g)) *
        (if y.2.2 = x.2.2 then 1 else 0) := by
  rw [prod_partition M N hMN]
  have hfree (g : Free M N) :
      partitionEffect M N D v g.val (joinConfig M N y g.val) (joinConfig M N x g.val) =
        v g (x.1 g) * star (v g (y.1 g)) := by
    simp [partitionEffect, g.property.1, g.property.2]
  have hmark (g : Marked M) :
      partitionEffect M N D v g.val (joinConfig M N y g.val) (joinConfig M N x g.val) =
        D g (y.2.1 g) (x.2.1 g) := by simp [partitionEffect, g.property]
  have htrace (g : Traced N) :
      partitionEffect M N D v g.val (joinConfig M N y g.val) (joinConfig M N x g.val) =
        (1 : Mat H) (y.2.2 g) (x.2.2 g) := by
    have hm : ¬ M g.val := fun hm => g.property (hMN g.val hm)
    rw [joinConfig_traced M N hMN y g, joinConfig_traced M N hMN x g]
    simp [partitionEffect, hm, g.property]
  simp_rw [hfree, hmark, htrace]
  rw [traced_identity_product, Finset.prod_mul_distrib, ← star_prod]
  simp only [braProduct]
  ring

noncomputable def postFreeCoefficient (Ψ : A → B → (G → H) → ℂ)
    (v : Free M N → H → ℂ) : Matrix ((Marked M → H) × A) ((Traced N → H) × B) ℂ :=
  fun x y => ∑ f : Free M N → H,
    Ψ x.2 y.2 (joinConfig M N (f, (x.1, y.1))) * braProduct M N v f

omit [Fintype A] [DecidableEq H] in
private theorem postFree_gram_expansion (Ψ : A → B → (G → H) → ℂ)
    (v : Free M N → H → ℂ) (m m' : Marked M → H) (r s : A) :
    (postFreeCoefficient M N Ψ v * (postFreeCoefficient M N Ψ v).conjTranspose)
      (m, r) (m', s) =
      ∑ p : Traced N → H, ∑ b : B, ∑ f : Free M N → H, ∑ f' : Free M N → H,
        (Ψ r b (joinConfig M N (f, (m, p))) * braProduct M N v f) *
          star (Ψ s b (joinConfig M N (f', (m', p))) * braProduct M N v f') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    postFreeCoefficient, star_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

omit [Fintype A] in
private theorem contraction_split_entries (hMN : ∀ g, M g → N g)
    (Ψ : A → B → (G → H) → ℂ) (D : Marked M → Mat H)
    (v : Free M N → H → ℂ) (r s : A) :
    contractionMultilinear Ψ (partitionEffect M N D v) r s =
      ∑ b : B, ∑ f : Free M N → H, ∑ m : Marked M → H, ∑ p : Traced N → H,
        ∑ f' : Free M N → H, ∑ m' : Marked M → H,
          Ψ r b (joinConfig M N (f, (m, p))) * star (Ψ s b (joinConfig M N (f', (m', p)))) *
            (braProduct M N v f * star (braProduct M N v f') *
              (∏ g : Marked M, D g (m' g) (m g))) := by
  classical
  rw [contractionMultilinear_apply]
  have hreindex :
      (∑ b : B, ∑ x : G → H, ∑ y : G → H,
        Ψ r b x * star (Ψ s b y) * ∏ g, partitionEffect M N D v g (y g) (x g)) =
      ∑ b : B,
        ∑ x : (Free M N → H) × ((Marked M → H) × (Traced N → H)),
        ∑ y : (Free M N → H) × ((Marked M → H) × (Traced N → H)),
        Ψ r b (joinConfig M N x) * star (Ψ s b (joinConfig M N y)) *
          ∏ g, partitionEffect M N D v g (joinConfig M N y g) (joinConfig M N x g) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [← (splitConfig M N hMN).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    rw [← (splitConfig M N hMN).symm.sum_comp]
    rfl
  rw [hreindex]
  simp only [effectProduct_split M N hMN, Fintype.sum_prod_type, mul_assoc,
    mul_ite, mul_one, mul_zero]
  simp

omit [Fintype A] in
/-- Exact finite reassociation: trace the identity gates, apply the free
rank-one measurement bras, and only then contract the marked effects.
The remaining matrix is the actual Gram matrix of the post-measurement
coefficients, not a stipulated reduced density. -/
theorem partition_contraction (hMN : ∀ g, M g → N g)
    (Ψ : A → B → (G → H) → ℂ) (D : Marked M → Mat H)
    (v : Free M N → H → ℂ) :
    contractionMultilinear Ψ (partitionEffect M N D v) =
      fun r s => ∑ m : Marked M → H, ∑ m' : Marked M → H,
        (∏ g : Marked M, D g (m' g) (m g)) *
          (postFreeCoefficient M N Ψ v * (postFreeCoefficient M N Ψ v).conjTranspose)
            (m, r) (m', s) := by
  classical
  ext r s
  rw [contraction_split_entries M N hMN]
  simp_rw [postFree_gram_expansion M N, Finset.mul_sum]
  let F : B → (Free M N → H) → (Marked M → H) → (Traced N → H) →
      (Free M N → H) → (Marked M → H) → ℂ := fun b f m p f' m' =>
    Ψ r b (joinConfig M N (f, (m, p))) * star (Ψ s b (joinConfig M N (f', (m', p)))) *
      (braProduct M N v f * star (braProduct M N v f') *
        (∏ g : Marked M, D g (m' g) (m g)))
  let e : (B × (Free M N → H) × (Marked M → H) × (Traced N → H) ×
      (Free M N → H) × (Marked M → H)) ≃
      ((Marked M → H) × (Marked M → H) × (Traced N → H) × B ×
        (Free M N → H) × (Free M N → H)) := {
    toFun z := (z.2.2.1, z.2.2.2.2.2, z.2.2.2.1, z.1, z.2.1, z.2.2.2.2.1)
    invFun z := (z.2.2.2.1, z.2.2.2.2.1, z.1, z.2.2.1, z.2.2.2.2.2, z.2.1)
    left_inv := by rintro ⟨b, f, m, p, f', m'⟩; rfl
    right_inv := by rintro ⟨m, m', p, b, f, f'⟩; rfl }
  have hp : (∑ b : B, ∑ f : Free M N → H, ∑ m : Marked M → H, ∑ p : Traced N → H,
      ∑ f' : Free M N → H, ∑ m' : Marked M → H, F b f m p f' m') =
      ∑ m : Marked M → H, ∑ m' : Marked M → H, ∑ p : Traced N → H, ∑ b : B,
        ∑ f : Free M N → H, ∑ f' : Free M N → H, F b f m p f' m' := by
    have hh : (∑ z : B × (Free M N → H) × (Marked M → H) × (Traced N → H) ×
        (Free M N → H) × (Marked M → H),
          F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) =
        ∑ z : (Marked M → H) × (Marked M → H) × (Traced N → H) × B ×
          (Free M N → H) × (Free M N → H),
          F z.2.2.2.1 z.2.2.2.2.1 z.1 z.2.2.1 z.2.2.2.2.2 z.2.1 := by
      apply Fintype.sum_equiv e
      intro z
      rfl
    simpa only [Fintype.sum_prod_type] using hh
  change (∑ b : B, ∑ f : Free M N → H, ∑ m : Marked M → H, ∑ p : Traced N → H,
    ∑ f' : Free M N → H, ∑ m' : Marked M → H, F b f m p f' m') = _
  rw [hp]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro m' _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro f' _
  simp only [F, star_mul]
  ring

variable {q : ℕ}

noncomputable def physicalPartitionEffect (U : G → Matrix.unitaryGroup (Pair q) ℂ)
    (g : G) : Mat (Pair q × Pair q) :=
  if M g then spinEffect (U g) false else if N g then choiEffect (U g).val else 1

noncomputable def postChoiCoefficient
    (Ψ : A → B → (G → Pair q × Pair q) → ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) :
    Matrix ((Marked M → Pair q × Pair q) × A) ((Traced N → Pair q × Pair q) × B) ℂ :=
  postFreeCoefficient M N Ψ (fun g x => choiBra (U g.val).val x.1 x.2)

omit [Fintype G] [Fintype A] [Fintype B] [DecidableEq G] in
theorem partitionEffect_choi (hq : 0 < q) (U : G → Matrix.unitaryGroup (Pair q) ℂ) :
    partitionEffect M N (fun g => spinEffect (U g.val) false)
      (fun g x => choiBra (U g.val).val x.1 x.2) = physicalPartitionEffect M N U := by
  funext g
  by_cases hm : M g
  · simp [partitionEffect, physicalPartitionEffect, hm]
  · by_cases hn : N g
    · simp only [partitionEffect, dif_neg hm, dif_pos hn, physicalPartitionEffect,
        if_neg hm, if_pos hn]
      ext x y
      exact (choiEffect_eq_bra_product hq (U g) y x).symm
    · simp [partitionEffect, physicalPartitionEffect, hm, hn]

omit [Fintype A] in
/-- The finite partition identity with the actual Haar--Choi measurement
and centered Choi effects. This is the concrete matrix represented by a
fixed cylinder after its free spins have recombined. -/
theorem actual_partition_contraction (hq : 0 < q) (hMN : ∀ g, M g → N g)
    (Ψ : A → B → (G → Pair q × Pair q) → ℂ)
    (U : G → Matrix.unitaryGroup (Pair q) ℂ) :
    contractionMultilinear Ψ (physicalPartitionEffect M N U) =
      fun r s => ∑ m : Marked M → Pair q × Pair q, ∑ m' : Marked M → Pair q × Pair q,
        (∏ g : Marked M, spinEffect (U g.val) false (m' g) (m g)) *
          (postChoiCoefficient M N Ψ U * (postChoiCoefficient M N Ψ U).conjTranspose)
            (m, r) (m', s) := by
  have h := partition_contraction M N hMN Ψ (fun g => spinEffect (U g.val) false)
    (fun g x => choiBra (U g.val).val x.1 x.2)
  rw [partitionEffect_choi M N hq U] at h
  exact h

end Research.QuantumPartitionContraction
