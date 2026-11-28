import Research.BrickworkGeometry

/-!
# Original measurement law on the actual geometric brickwork bonds

The endpoint-preserving wire inventory equivalence identifies the outgoing
intervals with the real bonds in the capacity proofs. Reference bonds have
empty opportunity fibers and remain unerased. The law below is the complete
pushforward of the original site-time Bernoulli mask on this same graph.
-/

namespace Research.BrickworkGraphMask

open scoped BigOperators
open Research.BrickworkMasks Research.BrickworkWireEquiv
open Research.BrickworkGeometry Research.MaskPushforward Research.TemporalCore

variable {L T : ℕ}

def graphOwner (hT : 0 < T) (o : Opportunity L T) : RealEdge L T :=
  (wireInventoryEquiv hT).symm (.inr (owner o))

def graphFiberEquiv (hT : 0 < T) (w : Wire L T) :
    Fiber (graphOwner hT) ((wireInventoryEquiv hT).symm (.inr w)) ≃ OwnerFiber w where
  toFun o := ⟨o.val, by
    have h := congrArg (wireInventoryEquiv hT) o.property
    simpa only [graphOwner, Equiv.apply_symm_apply, Sum.inr.injEq] using h⟩
  invFun o := ⟨o.val, by simp only [graphOwner, o.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reference_fiber_empty (hT : 0 < T) (i : Fin L) :
    IsEmpty (Fiber (graphOwner hT) ((wireInventoryEquiv hT).symm (.inl i))) := by
  refine ⟨fun o => ?_⟩
  have h := congrArg (wireInventoryEquiv hT) o.property
  simp only [graphOwner, Equiv.apply_symm_apply, Sum.inr_ne_inl] at h

noncomputable def graphMask (hT : 0 < T) (σ : Opportunity L T → Bool) :
    RealEdge L T → Bool := effective (graphOwner hT) σ

def graphProbability (hT : 0 < T) (p : ℝ) : RealEdge L T → ℝ :=
  effectiveParameter (graphOwner hT) (fun _ => p)

theorem graphMask_reference (hT : 0 < T) (σ : Opportunity L T → Bool) (i : Fin L) :
    graphMask hT σ ((wireInventoryEquiv hT).symm (.inl i)) = false := by
  letI := reference_fiber_empty hT i
  simp [graphMask, effective, anyMeasured]

theorem graphMask_wire (hT : 0 < T) (σ : Opportunity L T → Bool) (w : Wire L T) :
    graphMask hT σ ((wireInventoryEquiv hT).symm (.inr w)) = effectiveMask σ w := by
  classical
  unfold graphMask effectiveMask effective anyMeasured
  congr 1
  apply propext
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨graphFiberEquiv hT w o, ho⟩
  · rintro ⟨o, ho⟩
    exact ⟨(graphFiberEquiv hT w).symm o, ho⟩

theorem graphProbability_reference (hT : 0 < T) (p : ℝ) (i : Fin L) :
    graphProbability hT p ((wireInventoryEquiv hT).symm (.inl i)) = 0 := by
  letI := reference_fiber_empty hT i
  simp [graphProbability, effectiveParameter]

theorem graphProbability_wire (hT : 0 < T) (p : ℝ) (w : Wire L T) :
    graphProbability hT p ((wireInventoryEquiv hT).symm (.inr w)) =
      edgeProbability p w := by
  simp only [graphProbability, effectiveParameter, Finset.prod_const,
    Finset.card_univ, edgeProbability, intervalLength]
  rw [Fintype.card_congr (graphFiberEquiv hT w)]

/-- The raw opportunities induce independent effective erasures on exactly
the bonds used by the geometric capacity theorems, including deterministic
unerased reference bonds. -/
theorem raw_graph_mask_mass (hT : 0 < T) (p : ℝ) (η : RealEdge L T → Bool) :
    (∑ σ : Opportunity L T → Bool,
      if graphMask hT σ = η then maskMass (fun _ => p) σ else 0) =
        maskMass (graphProbability hT p) η :=
  effective_mask_mass (graphOwner hT) (fun _ => p) η

theorem raw_graph_expectation (hT : 0 < T) (p : ℝ)
    (F : (RealEdge L T → Bool) → ℝ) :
    (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ * F (graphMask hT σ)) =
      ∑ η : RealEdge L T → Bool, maskMass (graphProbability hT p) η * F η :=
  effective_expectation (graphOwner hT) (fun _ => p) F

theorem graphProbability_bounds (hT : 0 < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e : RealEdge L T) :
    0 ≤ graphProbability hT p e ∧ graphProbability hT p e ≤ 1 ∧
      graphProbability hT p e ≤ 2 * p := by
  obtain ⟨d, rfl⟩ := (wireInventoryEquiv hT).symm.surjective e
  cases d with
  | inl i =>
    rw [graphProbability_reference]
    exact ⟨le_rfl, zero_le_one, mul_nonneg (by norm_num) hp0⟩
  | inr w =>
    rw [graphProbability_wire]
    exact ⟨edgeProbability_nonneg p hp0 hp1 w, edgeProbability_le_one p hp1 w,
      edgeProbability_le_two_mul p hp0 w⟩

/-- Exact averaging of a genuine geometric cut's survival factor under the
original measurement-mask law. No effective independence is supplied. -/
theorem raw_cut_erasure_exact (hT : 0 < T) (p t : ℝ) (S : Finset (RealEdge L T)) :
    (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
      survivalFactor t (graphMask hT σ) S) =
        ∏ e ∈ S, (graphProbability hT p e + (1 - graphProbability hT p e) * t) := by
  rw [raw_graph_expectation hT p (fun η => survivalFactor t η S)]
  exact independent_erasure_exact _ t S

/-- The manuscript's `tau^r` bound now follows from the elementary masks on
the actual graph, with each reference bond automatically charged its sharper
unerased factor. -/
theorem raw_cut_erasure_le (hT : 0 < T) {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (S : Finset (RealEdge L T)) :
    (∑ σ : Opportunity L T → Bool, maskMass (fun _ => p) σ *
      survivalFactor t (graphMask hT σ) S) ≤
        (2 * p + (1 - 2 * p) * t) ^ S.card := by
  rw [raw_cut_erasure_exact]
  calc
    _ ≤ ∏ _e ∈ S, (2 * p + (1 - 2 * p) * t) := by
      apply Finset.prod_le_prod
      · intro e _
        obtain ⟨he0, he1, _⟩ := graphProbability_bounds hT hp0 hp1 e
        exact add_nonneg he0 (mul_nonneg (sub_nonneg.mpr he1) ht0)
      · intro e _
        have he := (graphProbability_bounds hT hp0 hp1 e).2.2
        have h := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht1)
        nlinarith
    _ = _ := by simp

end Research.BrickworkGraphMask
