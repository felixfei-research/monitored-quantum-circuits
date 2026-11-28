import Research.HaarBornLaw

/-!
# Exact reduction of repeated endpoint measurements

An odd brickwork layer acts only on the interior sites. In the endpoint /
interior basis its operator is I ⊗ V. The calculation below keeps arbitrary
interior record operators and arbitrary full even-layer operators. It moves
the idle-layer endpoint measurements back to their actual outgoing-wire
intervals. Inconsistent repeated outcomes give the zero Kraus operator.
The result is propagated through any number of two-layer blocks.
-/

namespace Research.IdleRecordReduction

open Research.HaarChoiCore

def mergeLabel {q : ℕ} : Option (Fin q) → Option (Fin q) → Option (Fin q)
  | none, b => b
  | some a, _ => some a

def compatibleLabel {q : ℕ} : Option (Fin q) → Option (Fin q) → Prop
  | some a, some b => a = b
  | _, _ => True

instance compatibleLabelDecidable {q : ℕ} (a b : Option (Fin q)) :
    Decidable (compatibleLabel a b) := by
  cases a <;> cases b <;> unfold compatibleLabel <;> infer_instance

def mergeLabels {q : ℕ} (a b : Labels q) : Labels q :=
  (mergeLabel a.1 b.1, mergeLabel a.2 b.2)

def compatibleLabels {q : ℕ} (a b : Labels q) : Prop :=
  compatibleLabel a.1 b.1 ∧ compatibleLabel a.2 b.2

instance compatibleLabelsDecidable {q : ℕ} (a b : Labels q) :
    Decidable (compatibleLabels a b) :=
  inferInstanceAs (Decidable (compatibleLabel a.1 b.1 ∧ compatibleLabel a.2 b.2))

theorem projectorCoeff_repeated {q : ℕ} (a b : Option (Fin q)) (z : Fin q) :
    projectorCoeff b z * projectorCoeff a z =
      if compatibleLabel a b then projectorCoeff (mergeLabel a b) z else 0 := by
  cases a with
  | none => cases b <;> simp [projectorCoeff, compatibleLabel, mergeLabel]
  | some a =>
    cases b with
    | none => simp [projectorCoeff, compatibleLabel, mergeLabel]
    | some b =>
      by_cases hab : a = b
      · subst b
        by_cases hza : z = a <;> simp [projectorCoeff, compatibleLabel, mergeLabel, hza]
      · by_cases hza : z = a
        · subst z
          simp [projectorCoeff, compatibleLabel, hab]
        · simp [projectorCoeff, compatibleLabel, hab, hza]

noncomputable def endpointProjector {q : ℕ} (m : Labels q) : Matrix (Pair q) (Pair q) ℂ :=
  Matrix.diagonal (fun z => projectorCoeff m.1 z.1 * projectorCoeff m.2 z.2)

theorem endpointProjector_repeated {q : ℕ} (a b : Labels q) :
    endpointProjector b * endpointProjector a =
      if compatibleLabels a b then endpointProjector (mergeLabels a b) else 0 := by
  classical
  unfold endpointProjector
  rw [Matrix.diagonal_mul_diagonal]
  have hc (z : Pair q) :
      (projectorCoeff b.1 z.1 * projectorCoeff b.2 z.2) *
        (projectorCoeff a.1 z.1 * projectorCoeff a.2 z.2) =
      (projectorCoeff b.1 z.1 * projectorCoeff a.1 z.1) *
        (projectorCoeff b.2 z.2 * projectorCoeff a.2 z.2) := by ring
  simp_rw [hc, projectorCoeff_repeated]
  by_cases h₁ : compatibleLabel a.1 b.1 <;>
    by_cases h₂ : compatibleLabel a.2 b.2 <;>
      simp [compatibleLabels, mergeLabels, h₁, h₂]

variable {q : ℕ} {M : Type*} [Fintype M] [DecidableEq M]

/-- Actual two-layer Kraus product: endpoint and interior measurements
after each layer, with endpoints idle in the second layer. -/
noncomputable def rawBlock (a b : Labels q) (N₀ N₁ V : Matrix M M ℂ)
    (U : Matrix (Pair q × M) (Pair q × M) ℂ) : Matrix (Pair q × M) (Pair q × M) ℂ :=
  Matrix.kronecker (endpointProjector b) N₁ *
    Matrix.kronecker (1 : Matrix (Pair q) (Pair q) ℂ) V *
    Matrix.kronecker (endpointProjector a) N₀ * U

noncomputable def reducedBlock (a b : Labels q) (N₀ N₁ V : Matrix M M ℂ)
    (U : Matrix (Pair q × M) (Pair q × M) ℂ) : Matrix (Pair q × M) (Pair q × M) ℂ :=
  Matrix.kronecker (1 : Matrix (Pair q) (Pair q) ℂ) N₁ *
    Matrix.kronecker (1 : Matrix (Pair q) (Pair q) ℂ) V *
    Matrix.kronecker (endpointProjector (mergeLabels a b)) N₀ * U

omit [DecidableEq M] in
/-- Repeated labels are treated before taking probabilities. Inconsistent
records vanish for every input; consistent records retain exactly one
endpoint projector on the preceding outgoing interval. -/
theorem rawBlock_eq (a b : Labels q) (N₀ N₁ V : Matrix M M ℂ)
    (U : Matrix (Pair q × M) (Pair q × M) ℂ) :
    rawBlock a b N₀ N₁ V U =
      if compatibleLabels a b then reducedBlock a b N₀ N₁ V U else 0 := by
  unfold rawBlock reducedBlock
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, endpointProjector_repeated]
  by_cases h : compatibleLabels a b
  · simp only [h, if_true]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  · simp [h]

noncomputable def rawCircuit
    (a b : ℕ → Labels q) (N₀ N₁ V : ℕ → Matrix M M ℂ)
    (U : ℕ → Matrix (Pair q × M) (Pair q × M) ℂ) :
    ℕ → Matrix (Pair q × M) (Pair q × M) ℂ
  | 0 => 1
  | n + 1 => rawBlock (a n) (b n) (N₀ n) (N₁ n) (V n) (U n) * rawCircuit a b N₀ N₁ V U n

noncomputable def reducedCircuit
    (a b : ℕ → Labels q) (N₀ N₁ V : ℕ → Matrix M M ℂ)
    (U : ℕ → Matrix (Pair q × M) (Pair q × M) ℂ) :
    ℕ → Matrix (Pair q × M) (Pair q × M) ℂ
  | 0 => 1
  | n + 1 => reducedBlock (a n) (b n) (N₀ n) (N₁ n) (V n) (U n) *
      reducedCircuit a b N₀ N₁ V U n

def consistentThrough (a b : ℕ → Labels q) : ℕ → Prop
  | 0 => True
  | n + 1 => consistentThrough a b n ∧ compatibleLabels (a n) (b n)

instance consistentThroughDecidable (a b : ℕ → Labels q) :
    (n : ℕ) → Decidable (consistentThrough a b n)
  | 0 => inferInstanceAs (Decidable True)
  | n + 1 =>
      letI := consistentThroughDecidable a b n
      inferInstanceAs (Decidable (consistentThrough a b n ∧ compatibleLabels (a n) (b n)))

/-- Full finite raw/effective Kraus equality, including all inconsistent
records as zero operators. No agreement of repeated outcomes is assumed. -/
theorem rawCircuit_eq
    (a b : ℕ → Labels q) (N₀ N₁ V : ℕ → Matrix M M ℂ)
    (U : ℕ → Matrix (Pair q × M) (Pair q × M) ℂ) (n : ℕ) :
    rawCircuit a b N₀ N₁ V U n =
      if consistentThrough a b n then reducedCircuit a b N₀ N₁ V U n else 0 := by
  induction n with
  | zero => simp [rawCircuit, reducedCircuit, consistentThrough]
  | succ n ih =>
    rw [rawCircuit, rawBlock_eq, ih]
    by_cases h₀ : consistentThrough a b n <;>
      by_cases h₁ : compatibleLabels (a n) (b n) <;>
        simp [h₀, h₁, consistentThrough, reducedCircuit]

/-- An unpaired last full layer can be included by left multiplication.
This covers odd horizons without inventing a final idle opportunity. -/
theorem rawCircuit_terminal_eq
    (a b : ℕ → Labels q) (N₀ N₁ V : ℕ → Matrix M M ℂ)
    (U : ℕ → Matrix (Pair q × M) (Pair q × M) ℂ) (n : ℕ)
    (Z : Matrix (Pair q × M) (Pair q × M) ℂ) :
    Z * rawCircuit a b N₀ N₁ V U n =
      if consistentThrough a b n then Z * reducedCircuit a b N₀ N₁ V U n else 0 := by
  rw [rawCircuit_eq]
  split_ifs <;> simp

end Research.IdleRecordReduction
