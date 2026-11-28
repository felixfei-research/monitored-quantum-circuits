import Research.HaarChoiCore
import Research.InstrumentTree
import Mathlib.Algebra.BigOperators.Fin

/-!
# The actual fixed-mask record space and restored joint law

Every measured outgoing slot contributes one Fin q label; an unmeasured
slot contributes exactly one choice. The resulting finite record space
has q^k elements. Its normalized uniform prior restores the physical Born
weights by the proved resource contraction, before any gate integration.
No enumeration of different measurement masks is included in this prior.
-/

namespace Research.HaarBornLaw

open scoped BigOperators
open Research.HaarChoiCore MeasureTheory

def SlotLabel (q : ℕ) : Bool → Type
  | false => PUnit
  | true => Fin q

instance slotLabelFintype (q : ℕ) (b : Bool) : Fintype (SlotLabel q b) := by
  cases b <;> unfold SlotLabel <;> exact inferInstance

abbrev Mask (G : ℕ) := Fin G → Bool × Bool

abbrev Record (q : ℕ) {G : ℕ} (η : Mask G) :=
  (g : Fin G) → SlotLabel q (η g).1 × SlotLabel q (η g).2

def measuredCount {G : ℕ} (η : Mask G) : ℕ :=
  ∑ g : Fin G, ((η g).1.toNat + (η g).2.toNat)

def slotOption {q : ℕ} (b : Bool) : SlotLabel q b → Option (Fin q) :=
  match b with
  | false => fun _ => none
  | true => fun a => some a

def labelArray {q G : ℕ} (η : Mask G) (r : Record q η) : ℕ → Labels q :=
  fun n => if hn : n < G then
    (slotOption (η ⟨n, hn⟩).1 (r ⟨n, hn⟩).1,
     slotOption (η ⟨n, hn⟩).2 (r ⟨n, hn⟩).2)
    else (none, none)

theorem slotLabel_card (q : ℕ) (b : Bool) :
    Fintype.card (SlotLabel q b) = q ^ b.toNat := by
  cases b <;> simp [SlotLabel, Fintype.card_fin]

/-- The record count is derived from the actual dependent label product. -/
theorem record_card (q : ℕ) {G : ℕ} (η : Mask G) :
    Fintype.card (Record q η) = q ^ measuredCount η := by
  simp only [Record, Fintype.card_pi, Fintype.card_prod, slotLabel_card, ← pow_add]
  unfold measuredCount
  exact Finset.prod_pow_eq_pow_sum _ _ q

theorem measured_slotOption {q : ℕ} (b : Bool) (a : SlotLabel q b) :
    measured (slotOption b a) = b.toNat := by
  cases b <;> rfl

theorem core_recordCount_eq_sum {q : ℕ} (m : ℕ → Labels q) (G : ℕ) :
    recordCount m G = ∑ n ∈ Finset.range G, (measured (m n).1 + measured (m n).2) := by
  induction G with
  | zero => simp [recordCount]
  | succ n ih =>
    rw [recordCount, Finset.sum_range_succ, ih]
    exact Nat.add_assoc _ _ _

/-- Every record in one fixed mask has exactly the same k as the resource
network normalization theorem; no count equality is assumed. -/
theorem labelArray_recordCount {q G : ℕ} (η : Mask G) (r : Record q η) :
    recordCount (labelArray η r) G = measuredCount η := by
  rw [core_recordCount_eq_sum, Finset.sum_range]
  unfold measuredCount
  apply Finset.sum_congr rfl
  intro g _
  simp only [labelArray, g.isLt, dite_true, measured_slotOption]

noncomputable def uniformPrior (q : ℕ) {G : ℕ} (η : Mask G) : ℝ :=
  ((q : ℝ) ^ measuredCount η)⁻¹

theorem uniformPrior_nonneg (q : ℕ) {G : ℕ} (η : Mask G) :
    0 ≤ uniformPrior q η := by
  exact inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg q) _)

/-- The auxiliary label prior is a probability distribution on precisely
the fixed-mask record space. -/
theorem uniformPrior_sum {q G : ℕ} (hq : 0 < q) (η : Mask G) :
    (∑ _r : Record q η, uniformPrior q η) = 1 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp only [Finset.sum_const, Finset.card_univ, record_card, nsmul_eq_mul,
    Nat.cast_pow, uniformPrior]
  exact mul_inv_cancel₀ (pow_ne_zero _ hqR)

/-- Pointwise physical record law after the fixed-mask auxiliary averaging.
The arbitrary real f may depend on both gates and the retained labels. -/
theorem fixedMask_joint_weight {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq S]
    (hq : 0 < q) (η : Mask G) (e : ℕ → Q ≃ Pair q × S)
    (U : ℕ → Gate q) (ψ : R → Q → ℂ) (f : Record q η → ℝ) :
    (∑ r : Record q η, uniformPrior q η *
      amplitudeWeight (resourceAmplitude e U (labelArray η r) ψ G) * f r) =
      ∑ r : Record q η,
        amplitudeWeight (physicalAmplitude e U (labelArray η r) ψ G) * f r := by
  apply Finset.sum_congr rfl
  intro r _
  have hw := restored_record_weight hq e U (labelArray η r) ψ G
  rw [labelArray_recordCount η r] at hw
  exact congrArg (fun w => w * f r) hw

/-- The joint-law equality survives integration over any gate distribution.
The equality is pointwise before integration; no exchange of sums or integrals
and no additional amplitude/weight hypothesis are used. -/
theorem fixedMask_joint_integral {q G : ℕ} {Q S R Ω : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq S] [MeasurableSpace Ω]
    (hq : 0 < q) (η : Mask G) (e : ℕ → Q ≃ Pair q × S)
    (U : Ω → ℕ → Gate q) (ψ : R → Q → ℂ) (f : Ω → Record q η → ℝ)
    (μ : Measure Ω) :
    (∫ ω, ∑ r : Record q η, uniformPrior q η *
      amplitudeWeight (resourceAmplitude e (U ω) (labelArray η r) ψ G) * f ω r ∂μ) =
      ∫ ω, ∑ r : Record q η,
        amplitudeWeight (physicalAmplitude e (U ω) (labelArray η r) ψ G) * f ω r ∂μ := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω => fixedMask_joint_weight hq η e (U ω) ψ (f ω))

def localLabels {q : ℕ} (η : Bool × Bool)
    (r : SlotLabel q η.1 × SlotLabel q η.2) : Labels q :=
  (slotOption η.1 r.1, slotOption η.2 r.2)

theorem slot_projector_complete {q : ℕ} (b : Bool) (z : Fin q) :
    (∑ r : SlotLabel q b, star (projectorCoeff (slotOption b r) z) *
      projectorCoeff (slotOption b r) z) = 1 := by
  cases b <;> simp [SlotLabel, slotOption, projectorCoeff, apply_ite]

theorem two_slot_projectors_complete {q : ℕ} (η : Bool × Bool) (z : Pair q) :
    (∑ r : SlotLabel q η.1 × SlotLabel q η.2,
      star (projectorCoeff (localLabels η r).1 z.1 *
        projectorCoeff (localLabels η r).2 z.2) *
      (projectorCoeff (localLabels η r).1 z.1 *
        projectorCoeff (localLabels η r).2 z.2)) = 1 := by
  simp only [Fintype.sum_prod_type, localLabels, star_mul]
  calc
    _ = (∑ a : SlotLabel q η.1, star (projectorCoeff (slotOption η.1 a) z.1) *
          projectorCoeff (slotOption η.1 a) z.1) *
        (∑ b : SlotLabel q η.2, star (projectorCoeff (slotOption η.2 b) z.2) *
          projectorCoeff (slotOption η.2 b) z.2) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = 1 := by rw [slot_projector_complete, slot_projector_complete, mul_one]

theorem embeddedGate_eq_kronecker {q : ℕ} {Q S : Type*} [DecidableEq S]
    (e : Q ≃ Pair q × S) (U : Gate q) :
    embeddedGate e U = (Matrix.kronecker U (1 : Matrix S S ℂ)).submatrix e e := by
  ext z w
  simp [embeddedGate, Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply]

/-- A genuine unitary two-site gate remains unitary on the full wire frontier.
The spectator identity and basis placement are explicitly accounted for. -/
theorem embeddedGate_unitary {q : ℕ} {Q S : Type*} [Fintype Q] [Fintype S]
    [DecidableEq Q] [DecidableEq S] (e : Q ≃ Pair q × S) (U : Gate q)
    (hU : U.conjTranspose * U = 1) :
    (embeddedGate e U).conjTranspose * embeddedGate e U = 1 := by
  rw [embeddedGate_eq_kronecker, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hU, one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- Sum over exactly the labels of a fixed two-bit mask. Completeness is
derived for the actual output-projector times embedded-unitary matrices. -/
theorem fixedMask_local_kraus_complete {q : ℕ} {Q S : Type*}
    [Fintype Q] [Fintype S] [DecidableEq Q] [DecidableEq S]
    (η : Bool × Bool) (e : Q ≃ Pair q × S) (U : Gate q)
    (hU : U.conjTranspose * U = 1) :
    (∑ r : SlotLabel q η.1 × SlotLabel q η.2,
      (physicalKraus e U (localLabels η r)).conjTranspose *
        physicalKraus e U (localLabels η r)) = 1 := by
  let D : (SlotLabel q η.1 × SlotLabel q η.2) → Matrix Q Q ℂ :=
    fun r => Matrix.diagonal (fun z => projectorCoeff (localLabels η r).1 (e z).1.1 *
      projectorCoeff (localLabels η r).2 (e z).1.2)
  have hD : (∑ r, (D r).conjTranspose * D r) = 1 := by
    ext z w
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.sum_apply, Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply]
    by_cases hzw : z = w
    · subst w
      simpa using two_slot_projectors_complete η (e z).1
    · simp [hzw]
  calc
    _ = (embeddedGate e U).conjTranspose *
        (∑ r, (D r).conjTranspose * D r) * embeddedGate e U := by
      simp only [D, physicalKraus, Matrix.conjTranspose_mul,
        Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hD, mul_one, embeddedGate_unitary e U hU]

/-- Actual projected-unitary records have nonnegative Born weights summing
to one for a normalized input; abstract completeness is no longer an input. -/
theorem fixedMask_local_born_probability {q : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (η : Bool × Bool) (e : Q ≃ Pair q × S) (U : Gate q)
    (hU : U.conjTranspose * U = 1) (ψ : Matrix R Q ℂ)
    (hψ : Research.BornConservation.bornWeight ψ = 1) :
    (∀ r : SlotLabel q η.1 × SlotLabel q η.2,
      0 ≤ Research.BornConservation.bornWeight
        (Research.BornConservation.branch ψ (physicalKraus e U (localLabels η r)))) ∧
    (∑ r : SlotLabel q η.1 × SlotLabel q η.2,
      Research.BornConservation.bornWeight
        (Research.BornConservation.branch ψ (physicalKraus e U (localLabels η r)))) = 1 := by
  refine ⟨fun r => Research.BornConservation.bornWeight_nonneg _, ?_⟩
  exact Research.BornConservation.sum_bornWeight_branch_eq_one ψ _
    (fixedMask_local_kraus_complete η e U hU) hψ

/-- The same physical matrices instantiate the pre-existing record tree.
Each depth has only the labels selected by its fixed two-bit mask. -/
noncomputable def physicalInstrument {q : ℕ} {Q S : Type*}
    [Fintype Q] [DecidableEq Q] [DecidableEq S]
    (η : ℕ → Bool × Bool) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) :
    Research.InstrumentTree.Instrument.{0, _, 0}
      (fun n => SlotLabel q (η n).1 × SlotLabel q (η n).2) (fun _ => Q) :=
  fun n _ r => physicalKraus (e n) (U n) (localLabels (η n) r)

theorem physicalInstrument_completeAt {q : ℕ} {Q S : Type*}
    [Fintype Q] [Fintype S] [DecidableEq Q] [DecidableEq S]
    (η : ℕ → Bool × Bool) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (n : ℕ) (hU : (U n).conjTranspose * U n = 1) :
    Research.InstrumentTree.CompleteAt (physicalInstrument η e U) n := by
  intro h
  exact fixedMask_local_kraus_complete (η n) (e n) (U n) hU

/-- All depths of the actual projected-unitary circuit have normalized Born
probabilities. Only the gates preceding the selected depth must be unitary.
The recursive History encoding and the finite dependent Record encoding above
are kept separate; this theorem does not assume their correspondence. -/
theorem physicalInstrument_tree_probability {q : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (η : ℕ → Bool × Bool) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (ψ : Matrix R Q ℂ) (N : ℕ)
    (hU : ∀ n, n < N → (U n).conjTranspose * U n = 1)
    (hψ : Research.BornConservation.bornWeight ψ = 1) :
    (∀ h : Research.InstrumentTree.History.{0, 0}
        (fun n => SlotLabel q (η n).1 × SlotLabel q (η n).2) N,
      0 ≤ Research.BornConservation.bornWeight
        (Research.InstrumentTree.amplitude ψ (physicalInstrument η e U) N h)) ∧
    (∑ h : Research.InstrumentTree.History.{0, 0}
        (fun n => SlotLabel q (η n).1 × SlotLabel q (η n).2) N,
      Research.BornConservation.bornWeight
        (Research.InstrumentTree.amplitude ψ (physicalInstrument η e U) N h)) = 1 := by
  exact Research.InstrumentTree.tree_probability
    (A := fun n => SlotLabel q (η n).1 × SlotLabel q (η n).2) (Q := fun _ => Q)
    ψ (physicalInstrument η e U) N
    (fun n hn => physicalInstrument_completeAt η e U n (hU n hn)) hψ

/-- The finite circuit uses only the record entries preceding its depth. -/
theorem physicalAmplitude_labels_congr {q : ℕ} {Q S R : Type*}
    [Fintype Q] [DecidableEq S]
    (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q) (ψ : R → Q → ℂ)
    (m m' : ℕ → Labels q) (G : ℕ) (hm : ∀ n, n < G → m n = m' n) :
    physicalAmplitude e U m ψ G = physicalAmplitude e U m' ψ G := by
  induction G with
  | zero => rfl
  | succ G ih =>
    simp only [physicalAmplitude]
    rw [hm G (Nat.lt_succ_self G), ih (fun n hn => hm n (Nat.lt.step hn))]

theorem labelArray_snoc_before {q G : ℕ} (η : Mask (G + 1))
    (r : Record q (fun i : Fin G => η i.castSucc))
    (a : SlotLabel q (η (Fin.last G)).1 × SlotLabel q (η (Fin.last G)).2)
    (n : ℕ) (hn : n < G) :
    labelArray η (Fin.snoc r a) n =
      labelArray (fun i : Fin G => η i.castSucc) r n := by
  have hn' : n < G + 1 := Nat.lt.step hn
  have hs : Fin.snoc
      (α := fun i => SlotLabel q (η i).1 × SlotLabel q (η i).2) r a ⟨n, hn'⟩ =
      r ⟨n, hn⟩ :=
    Fin.snoc_castSucc
      (α := fun i => SlotLabel q (η i).1 × SlotLabel q (η i).2) a r ⟨n, hn⟩
  simp only [labelArray, hn', hn, dite_true, hs]
  rfl

theorem labelArray_snoc_last {q G : ℕ} (η : Mask (G + 1))
    (r : Record q (fun i : Fin G => η i.castSucc))
    (a : SlotLabel q (η (Fin.last G)).1 × SlotLabel q (η (Fin.last G)).2) :
    labelArray η (Fin.snoc r a) G = localLabels (η (Fin.last G)) a := by
  simp only [labelArray, Nat.lt_succ_self, dite_true]
  change localLabels (η (Fin.last G))
    (Fin.snoc (α := fun i => SlotLabel q (η i).1 × SlotLabel q (η i).2)
      r a (Fin.last G)) = _
  rw [Fin.snoc_last]

/-- Splitting the actual dependent record product into its prefix and last
label gives the chronological physical branch, not an assumed encoding law. -/
theorem physicalAmplitude_snoc {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [DecidableEq Q] [DecidableEq S]
    (η : Mask (G + 1)) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (ψ : R → Q → ℂ) (r : Record q (fun i : Fin G => η i.castSucc))
    (a : SlotLabel q (η (Fin.last G)).1 × SlotLabel q (η (Fin.last G)).2) :
    physicalAmplitude e U (labelArray η (Fin.snoc r a)) ψ (G + 1) =
      Research.BornConservation.branch
        (physicalAmplitude e U (labelArray (fun i : Fin G => η i.castSucc) r) ψ G)
        (physicalKraus (e G) (U G) (localLabels (η (Fin.last G)) a)) := by
  rw [physicalAmplitude, labelArray_snoc_last]
  rw [physicalAmplitude_labels_congr e U ψ _ _ G
    (fun n hn => labelArray_snoc_before η r a n hn)]
  funext r' z
  rw [physicalStep_eq_mulVec]
  simp only [Research.BornConservation.branch, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- The exact finite dependent Record enumeration conserves Born mass.
The proof splits off the last actual label using Fin.snocEquiv and sums
the actual projected-unitary Kraus family, with no record-mass hypothesis. -/
theorem fixedMask_physical_mass {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (ψ : R → Q → ℂ) (hU : ∀ n, n < G → (U n).conjTranspose * U n = 1) :
    (∑ r : Record q η,
      amplitudeWeight (physicalAmplitude e U (labelArray η r) ψ G)) =
      amplitudeWeight ψ := by
  induction G with
  | zero => simp [Record, physicalAmplitude]
  | succ G ih =>
    let η₀ : Mask G := fun i => η i.castSucc
    let A : Fin (G + 1) → Type :=
      fun i => SlotLabel q (η i).1 × SlotLabel q (η i).2
    calc
      _ = ∑ x : A (Fin.last G) × Record q η₀,
          amplitudeWeight (physicalAmplitude e U
            (labelArray η (Fin.snoc x.2 x.1)) ψ (G + 1)) := by
        exact ((Fin.snocEquiv A).sum_comp _).symm
      _ = ∑ r : Record q η₀, ∑ a : A (Fin.last G),
          Research.BornConservation.bornWeight
            (Research.BornConservation.branch
              (physicalAmplitude e U (labelArray η₀ r) ψ G)
              (physicalKraus (e G) (U G) (localLabels (η (Fin.last G)) a))) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro a _
        rw [physicalAmplitude_snoc]
        rfl
      _ = ∑ r : Record q η₀,
          amplitudeWeight (physicalAmplitude e U (labelArray η₀ r) ψ G) := by
        apply Finset.sum_congr rfl
        intro r _
        exact Research.BornConservation.sum_bornWeight_branch _ _
          (fixedMask_local_kraus_complete (η (Fin.last G)) (e G) (U G)
            (hU G (Nat.lt_succ_self G)))
      _ = amplitudeWeight ψ :=
        ih η₀ (fun n hn => hU n (Nat.lt.step hn))

theorem fixedMask_physical_probability {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (ψ : R → Q → ℂ) (hU : ∀ n, n < G → (U n).conjTranspose * U n = 1)
    (hψ : amplitudeWeight ψ = 1) :
    (∀ r : Record q η,
      0 ≤ amplitudeWeight (physicalAmplitude e U (labelArray η r) ψ G)) ∧
    (∑ r : Record q η,
      amplitudeWeight (physicalAmplitude e U (labelArray η r) ψ G)) = 1 := by
  exact ⟨fun r => Research.BornConservation.bornWeight_nonneg _,
    (fixedMask_physical_mass η e U ψ hU).trans hψ⟩

/-- The restored resource weights conserve exactly the same input mass on
the same fixed-mask record space used in the joint-law identity. -/
theorem fixedMask_resource_mass {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (hq : 0 < q) (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (ψ : R → Q → ℂ) (hU : ∀ n, n < G → (U n).conjTranspose * U n = 1) :
    (∑ r : Record q η, uniformPrior q η *
      amplitudeWeight (resourceAmplitude e U (labelArray η r) ψ G)) =
      amplitudeWeight ψ := by
  have hw := fixedMask_joint_weight hq η e U ψ (fun _ => 1)
  simp only [mul_one] at hw
  exact hw.trans (fixedMask_physical_mass η e U ψ hU)

theorem fixedMask_resource_probability {q G : ℕ} {Q S R : Type*}
    [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q] [DecidableEq S]
    (hq : 0 < q) (η : Mask G) (e : ℕ → Q ≃ Pair q × S) (U : ℕ → Gate q)
    (ψ : R → Q → ℂ) (hU : ∀ n, n < G → (U n).conjTranspose * U n = 1)
    (hψ : amplitudeWeight ψ = 1) :
    (∀ r : Record q η, 0 ≤ uniformPrior q η *
      amplitudeWeight (resourceAmplitude e U (labelArray η r) ψ G)) ∧
    (∑ r : Record q η, uniformPrior q η *
      amplitudeWeight (resourceAmplitude e U (labelArray η r) ψ G)) = 1 := by
  exact ⟨fun r => mul_nonneg (uniformPrior_nonneg q η)
      (Research.BornConservation.bornWeight_nonneg _),
    (fixedMask_resource_mass hq η e U ψ hU).trans hψ⟩

end Research.HaarBornLaw
