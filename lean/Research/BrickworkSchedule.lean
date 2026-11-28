import Research.QuantumVertexRegister
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The actual chronological matching schedule and its fixed spectator basis

Valid gates are sorted by their physical layer and left site. Each matching
pair is extracted from the full physical configuration, and its complement
is enumerated in increasing physical-site order. Both the ordering and the
local basis maps are constructed from the actual brick-wall gate subtype.
-/

namespace Research.BrickworkSchedule

open Research.QuantumVertexRegister Research.HaarChoiCore

variable {n T q : ℕ}

def gateKey (g : GateIndex n T) : ℕ := g.val.1.val * (2 * n) + g.val.2.val

theorem gateKey_injective : Function.Injective (gateKey (n := n) (T := T)) := by
  intro g h hkey
  apply Subtype.ext
  apply finProdFinEquiv.injective
  apply Fin.ext
  change g.val.2.val + (2 * n) * g.val.1.val = h.val.2.val + (2 * n) * h.val.1.val
  simpa only [gateKey, Nat.mul_comm, Nat.add_comm] using hkey

private def gateOrder (n T : ℕ) : LinearOrder (GateIndex n T) :=
  LinearOrder.lift' gateKey gateKey_injective

/-- The increasing enumeration of all valid matching gates. -/
noncomputable def schedule (n T : ℕ) : Fin (Fintype.card (GateIndex n T)) ≃ GateIndex n T := by
  letI := gateOrder n T
  exact (Fintype.orderIsoFinOfCardEq (GateIndex n T) rfl).toEquiv

theorem schedule_key_strictMono : StrictMono (fun j => gateKey (schedule n T j)) := by
  letI := gateOrder n T
  intro i j hij
  exact @OrderIso.strictMono (Fin (Fintype.card (GateIndex n T)))
    (GateIndex n T) inferInstance (gateOrder n T).toPreorder
    (Fintype.orderIsoFinOfCardEq (GateIndex n T) rfl) i j hij

theorem key_lt_of_time_lt (g h : GateIndex n T) (ht : g.val.1 < h.val.1) :
    gateKey g < gateKey h := by
  have hi := g.val.2.isLt
  have hmul := Nat.mul_le_mul_right (2 * n) (show g.val.1.val + 1 ≤ h.val.1.val from ht)
  dsimp [gateKey]
  rw [Nat.add_mul, one_mul] at hmul
  omega

theorem time_le_of_key_le (g h : GateIndex n T) (hk : gateKey g ≤ gateKey h) :
    g.val.1 ≤ h.val.1 := by
  by_contra hn
  have ht : h.val.1 < g.val.1 := lt_of_not_ge hn
  exact (not_lt_of_ge hk) (key_lt_of_time_lt h g ht)

theorem schedule_time_mono : Monotone (fun j => (schedule n T j).val.1) := by
  intro i j hij
  exact time_le_of_key_le _ _ (schedule_key_strictMono.monotone hij)

theorem rank_lt_iff_key_lt (g h : GateIndex n T) :
    (schedule n T).symm g < (schedule n T).symm h ↔ gateKey g < gateKey h := by
  simpa only [Equiv.apply_symm_apply] using
    (schedule_key_strictMono.lt_iff_lt (a := (schedule n T).symm g) (b := (schedule n T).symm h)).symm

theorem rank_lt_of_time_lt (g h : GateIndex n T) (ht : g.val.1 < h.val.1) :
    (schedule n T).symm g < (schedule n T).symm h :=
  (rank_lt_iff_key_lt g h).mpr (key_lt_of_time_lt g h ht)

def gateLeftSite (g : GateIndex n T) : Fin (2 * n) := g.val.2

def gateRightSite (g : GateIndex n T) : Fin (2 * n) :=
  ⟨g.val.2.val + 1, g.property.2⟩

theorem gateLeftSite_ne_right (g : GateIndex n T) : gateLeftSite g ≠ gateRightSite g := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [gateLeftSite, gateRightSite] at hv
  omega

def gateSite (g : GateIndex n T) (b : Bool) : Fin (2 * n) :=
  if b then gateRightSite g else gateLeftSite g

theorem gateSite_eq_wire (g : GateIndex n T) (b : Bool) :
    gateSite g b = (wireOfGate g b).val.2 := by
  cases b <;> rfl

/-- Gates in one matching layer cannot share a physical site. -/
theorem same_time_site_injective (g h : GateIndex n T) (a b : Bool)
    (ht : g.val.1 = h.val.1) (hs : gateSite g a = gateSite h b) : g = h := by
  have hgpar := g.property.1
  have hhpar := h.property.1
  have htv := congrArg Fin.val ht
  have hsv := congrArg Fin.val hs
  apply Subtype.ext
  apply Prod.ext ht
  apply Fin.ext
  cases a <;> cases b <;> dsimp [gateSite, gateLeftSite, gateRightSite] at hsv <;> omega

/-- Increasingly enumerated untouched physical sites for this actual gate. -/
def spectatorSites (g : GateIndex n T) : Finset (Fin (2 * n)) :=
  (Finset.univ.erase (gateLeftSite g)).erase (gateRightSite g)

theorem mem_spectatorSites (g : GateIndex n T) (i : Fin (2 * n)) :
    i ∈ spectatorSites g ↔ i ≠ gateLeftSite g ∧ i ≠ gateRightSite g := by
  simp only [spectatorSites, Finset.mem_erase, Finset.mem_univ, and_true]
  exact and_comm

theorem spectatorSites_card (g : GateIndex n T) : (spectatorSites g).card = 2 * n - 2 := by
  have hr : gateRightSite g ∈ Finset.univ.erase (gateLeftSite g) := by
    simp [Ne.symm (gateLeftSite_ne_right g)]
  rw [spectatorSites, Finset.card_erase_of_mem hr,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

noncomputable def spectatorIso (g : GateIndex n T) :
    Fin (2 * n - 2) ≃o {i // i ∈ spectatorSites g} :=
  (spectatorSites g).orderIsoOfFin (spectatorSites_card g)

theorem spectatorIso_strictMono (g : GateIndex n T) :
    StrictMono (fun j => (spectatorIso g j).val) :=
  (spectatorIso g).strictMono

/-- Every gate uses the same spectator type, canonically ordered by site. -/
noncomputable def gateBasis (g : GateIndex n T) :
    (Fin (2 * n) → Fin q) ≃ Pair q × (Fin (2 * n - 2) → Fin q) where
  toFun x := ((x (gateLeftSite g), x (gateRightSite g)), fun j => x (spectatorIso g j).val)
  invFun y i := if hl : i = gateLeftSite g then y.1.1
    else if hr : i = gateRightSite g then y.1.2
    else y.2 ((spectatorIso g).symm ⟨i, (mem_spectatorSites g i).mpr ⟨hl, hr⟩⟩)
  left_inv x := by
    funext i
    dsimp
    split_ifs with hl hr
    · rw [hl]
    · rw [hr]
    · rw [OrderIso.apply_symm_apply]
  right_inv y := by
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [Ne.symm (gateLeftSite_ne_right g)]
    · funext j
      have hl := ((mem_spectatorSites g _).mp (spectatorIso g j).property).1
      have hr := ((mem_spectatorSites g _).mp (spectatorIso g j).property).2
      dsimp
      simp only [dif_neg hl, dif_neg hr]
      change y.2 ((spectatorIso g).symm (spectatorIso g j)) = y.2 j
      rw [OrderIso.symm_apply_apply]

@[simp] theorem gateBasis_pair (g : GateIndex n T) (x : Fin (2 * n) → Fin q) :
    (gateBasis g x).1 = (x (gateLeftSite g), x (gateRightSite g)) := rfl

@[simp] theorem gateBasis_spectator (g : GateIndex n T) (x : Fin (2 * n) → Fin q)
    (j : Fin (2 * n - 2)) : (gateBasis g x).2 j = x (spectatorIso g j).val := rfl

@[simp] theorem gateBasis_symm_left (g : GateIndex n T) (y : Pair q × (Fin (2 * n - 2) → Fin q)) :
    (gateBasis g).symm y (gateLeftSite g) = y.1.1 := by
  simp [gateBasis]

@[simp] theorem gateBasis_symm_right (g : GateIndex n T) (y : Pair q × (Fin (2 * n - 2) → Fin q)) :
    (gateBasis g).symm y (gateRightSite g) = y.1.2 := by
  simp [gateBasis, Ne.symm (gateLeftSite_ne_right g)]

@[simp] theorem gateBasis_symm_spectator (g : GateIndex n T)
    (y : Pair q × (Fin (2 * n - 2) → Fin q)) (j : Fin (2 * n - 2)) :
    (gateBasis g).symm y (spectatorIso g j).val = y.2 j := by
  have h := congrArg (fun z => z.2 j) ((gateBasis g).apply_symm_apply y)
  exact h

/-- Replacing the pair leaves every other physical site unchanged. -/
theorem gateBasis_symm_untouched (g : GateIndex n T) (x : Fin (2 * n) → Fin q)
    (a : Pair q) (i : Fin (2 * n)) (hl : i ≠ gateLeftSite g) (hr : i ≠ gateRightSite g) :
    (gateBasis g).symm (a, (gateBasis g x).2) i = x i := by
  change (if _ : i = gateLeftSite g then a.1 else if _ : i = gateRightSite g then a.2 else _) = x i
  simp only [dif_neg hl, dif_neg hr, gateBasis_spectator, OrderIso.apply_symm_apply]

end Research.BrickworkSchedule
