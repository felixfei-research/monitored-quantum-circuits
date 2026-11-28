import Research.QuantumDiamond
import Research.SpectralKyFan

/-!
# Polar transport of quantum effects and top-eigenvalue masses

The two explicit polar effect maps preserve positivity, the upper bound by
identity, the trace budget, and the weighted Gram trace. This avoids an
assumed nonzero-spectrum or SVD correspondence.
-/

namespace Research.QuantumKyFanTransport

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Research.QuantumCutCore Research.QuantumRecoveryMatrix Research.QuantumPolarDecoder
open Research.QuantumDiamond

variable {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

noncomputable def logicalSupport (A : Matrix Q (Fin d) ℂ) : Mat (Fin d) :=
  polarPartial A * (polarPartial A).conjTranspose

theorem polarPartial_support (A : Matrix Q (Fin d) ℂ) :
    polarPartial A * polarSupport A = polarPartial A := by
  have hPQ : polarSupport A * polarComplement A = 0 := by
    rw [polarComplement, mul_sub, mul_one, polarSupport_idempotent, sub_self]
  have hDQ : polarPartial A * polarComplement A = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    calc
      _ = polarComplement A * (polarSupport A * polarComplement A) := by
        simp only [Matrix.conjTranspose_mul, (polarComplement_isHermitian A).eq,
          polarSupport, Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, Matrix.mul_zero]
  rw [polarComplement, Matrix.mul_sub, Matrix.mul_one] at hDQ
  exact (sub_eq_zero.mp hDQ).symm

omit [DecidableEq Q] in
theorem logicalSupport_isHermitian (A : Matrix Q (Fin d) ℂ) :
    (logicalSupport A).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _

theorem logicalSupport_idempotent (A : Matrix Q (Fin d) ℂ) :
    logicalSupport A * logicalSupport A = logicalSupport A := by
  calc
    _ = (polarPartial A * polarSupport A) * (polarPartial A).conjTranspose := by
      simp only [logicalSupport, polarSupport, Matrix.mul_assoc]
    _ = logicalSupport A := by rw [polarPartial_support]; rfl

theorem logicalComplement_posSemidef (A : Matrix Q (Fin d) ℂ) :
    ((1 : Mat (Fin d)) - logicalSupport A).PosSemidef := by
  have hH : ((1 : Mat (Fin d)) - logicalSupport A).IsHermitian :=
    Matrix.isHermitian_one.sub (logicalSupport_isHermitian A)
  have hsq : ((1 : Mat (Fin d)) - logicalSupport A) * (1 - logicalSupport A) =
      1 - logicalSupport A := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul,
      logicalSupport_idempotent]
    abel
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Mat (Fin d)) - logicalSupport A)
  simpa only [hH.eq, hsq] using h

noncomputable def toLogicalEffect (A : Matrix Q (Fin d) ℂ) (P : Mat Q) : Mat (Fin d) :=
  polarPartial A * P * (polarPartial A).conjTranspose

noncomputable def toPhysicalEffect (A : Matrix Q (Fin d) ℂ) (P : Mat (Fin d)) : Mat Q :=
  (polarPartial A).conjTranspose * P * polarPartial A

omit [DecidableEq Q] in
theorem toLogicalEffect_posSemidef (A : Matrix Q (Fin d) ℂ) (P : Mat Q)
    (hP : P.PosSemidef) : (toLogicalEffect A P).PosSemidef :=
  hP.mul_mul_conjTranspose_same _

omit [DecidableEq Q] in
theorem toPhysicalEffect_posSemidef (A : Matrix Q (Fin d) ℂ) (P : Mat (Fin d))
    (hP : P.PosSemidef) : (toPhysicalEffect A P).PosSemidef :=
  hP.conjTranspose_mul_mul_same _

theorem toLogicalEffect_le_one (A : Matrix Q (Fin d) ℂ) (P : Mat Q)
    (hP1 : ((1 : Mat Q) - P).PosSemidef) :
    ((1 : Mat (Fin d)) - toLogicalEffect A P).PosSemidef := by
  have h := (logicalComplement_posSemidef A).add
    (hP1.mul_mul_conjTranspose_same (polarPartial A))
  convert h using 1
  simp only [toLogicalEffect, logicalSupport, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

theorem toPhysicalEffect_le_one (A : Matrix Q (Fin d) ℂ) (P : Mat (Fin d))
    (hP1 : ((1 : Mat (Fin d)) - P).PosSemidef) :
    ((1 : Mat Q) - toPhysicalEffect A P).PosSemidef := by
  have h := (polarComplement_posSemidef A).add
    (hP1.conjTranspose_mul_mul_same (polarPartial A))
  convert h using 1
  simp only [toPhysicalEffect, polarComplement, polarSupport,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

omit [DecidableEq Q] in
theorem toLogicalEffect_trace (A : Matrix Q (Fin d) ℂ) (P : Mat Q) :
    realTrace (toLogicalEffect A P) = realTrace (P * polarSupport A) := by
  unfold toLogicalEffect polarSupport realTrace
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

omit [DecidableEq Q] in
theorem toPhysicalEffect_trace (A : Matrix Q (Fin d) ℂ) (P : Mat (Fin d)) :
    realTrace (toPhysicalEffect A P) = realTrace (P * logicalSupport A) := by
  unfold toPhysicalEffect logicalSupport realTrace
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem toLogicalEffect_trace_le (A : Matrix Q (Fin d) ℂ) (P : Mat Q) (hP : P.PosSemidef) :
    realTrace (toLogicalEffect A P) ≤ realTrace P := by
  rw [toLogicalEffect_trace]
  simpa only [one_smul, one_mul] using
    realTrace_mul_le_scalar P (polarSupport A) hP 1 (by
      simpa only [one_smul] using polarComplement_posSemidef A)

theorem toPhysicalEffect_trace_le (A : Matrix Q (Fin d) ℂ) (P : Mat (Fin d)) (hP : P.PosSemidef) :
    realTrace (toPhysicalEffect A P) ≤ realTrace P := by
  rw [toPhysicalEffect_trace]
  simpa only [one_smul, one_mul] using
    realTrace_mul_le_scalar P (logicalSupport A) hP 1 (by
      simpa only [one_smul] using logicalComplement_posSemidef A)

private theorem sandwich_trace_pair {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix n m ℂ) (P : Mat m) (G : Mat n) :
    realTrace ((D * P * D.conjTranspose) * G) =
      realTrace (P * (D.conjTranspose * G * D)) := by
  unfold realTrace
  congr 1
  calc
    _ = Matrix.trace (D * (P * (D.conjTranspose * G))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((P * (D.conjTranspose * G)) * D) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Preserves the exact weighted Gram trace from the physical output to the code. -/
theorem toLogicalEffect_energy (A : Matrix Q (Fin d) ℂ) (P : Mat Q) :
    realTrace (toLogicalEffect A P * (A.conjTranspose * A)) =
      realTrace (P * (A * A.conjTranspose)) := by
  have hAdj : positiveKraus A * polarPartial A = A.conjTranspose := by
    have h := congrArg Matrix.conjTranspose (polar_factorization A)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (positiveKraus_posSemidef A).isHermitian.eq] using h
  have hG : (polarPartial A).conjTranspose * (A.conjTranspose * A) * polarPartial A =
      A * A.conjTranspose := by
    rw [← positiveKraus_sq, pow_two]
    calc
      _ = ((polarPartial A).conjTranspose * positiveKraus A) *
          (positiveKraus A * polarPartial A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [polar_factorization, hAdj]
  rw [toLogicalEffect, sandwich_trace_pair, hG]

omit [DecidableEq Q] in
/-- The reverse effect map uses the same polar factor; no second SVD,
reindexing, or eigenvalue-matching hypothesis is needed. -/
theorem toPhysicalEffect_energy (A : Matrix Q (Fin d) ℂ) (P : Mat (Fin d)) :
    realTrace (toPhysicalEffect A P * (A * A.conjTranspose)) =
      realTrace (P * (A.conjTranspose * A)) := by
  have hG : polarPartial A * (A * A.conjTranspose) * (polarPartial A).conjTranspose =
      A.conjTranspose * A := by
    calc
      _ = (polarPartial A * A) * (polarPartial A * A).conjTranspose := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = positiveKraus A * positiveKraus A := by
        rw [polarPartial_correct, (positiveKraus_posSemidef A).isHermitian.eq]
      _ = _ := by rw [← pow_two, positiveKraus_sq]
  have hs := sandwich_trace_pair (polarPartial A).conjTranspose P (A * A.conjTranspose)
  simp only [Matrix.conjTranspose_conjTranspose] at hs
  rw [toPhysicalEffect, hs, hG]

open Research.SpectralKyFan

/-- Actual equality of the top-R eigenvalue masses of the two Gram matrices.
It is derived through attained effects in both directions, not assumed as
a singular-value or Schmidt-spectrum premise. -/
theorem kyFan_gram_eq (A : Matrix Q (Fin d) ℂ) (r : ℕ)
    (hrQ : r ≤ Fintype.card Q) (hrd : r ≤ d) :
    kyFan (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrQ =
      kyFan (A.conjTranspose * A) (Matrix.posSemidef_conjTranspose_mul_self A) r
        (by simpa using hrd) := by
  have hrd' : r ≤ Fintype.card (Fin d) := by simpa using hrd
  apply le_antisymm
  · obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect
      (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrQ
    have h := effect_le_kyFan (A.conjTranspose * A)
      (Matrix.posSemidef_conjTranspose_mul_self A) r hrd' (toLogicalEffect A P)
      (toLogicalEffect_posSemidef A P hP) (toLogicalEffect_le_one A P hP1)
      ((toLogicalEffect_trace_le A P hP).trans htr.le)
    rwa [toLogicalEffect_energy, hvalue] at h
  · obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect
      (A.conjTranspose * A) (Matrix.posSemidef_conjTranspose_mul_self A) r hrd'
    have h := effect_le_kyFan (A * A.conjTranspose)
      (Matrix.posSemidef_self_mul_conjTranspose A) r hrQ (toPhysicalEffect A P)
      (toPhysicalEffect_posSemidef A P hP) (toPhysicalEffect_le_one A P hP1)
      ((toPhysicalEffect_trace_le A P hP).trans htr.le)
    rwa [toPhysicalEffect_energy, hvalue] at h

/-- For R beyond the compressed dimension the original top-R mass is still
bounded by the common total trace, the branch used in the manuscript. -/
theorem kyFan_gram_le_trace (A : Matrix Q (Fin d) ℂ) (r : ℕ)
    (hrQ : r ≤ Fintype.card Q) :
    kyFan (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrQ ≤
      realTrace (A.conjTranspose * A) := by
  calc
    _ ≤ realTrace (A * A.conjTranspose) := kyFan_le_trace _ _ _ _
    _ = _ := congrArg Complex.re (Matrix.trace_mul_comm _ _)

section Transpose

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem transpose_energy (P ρ : Mat n) :
    realTrace (P.transpose * ρ) = realTrace (P * ρ.transpose) := by
  unfold realTrace
  rw [← Matrix.trace_transpose (P.transpose * ρ), Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

private theorem kyFan_transpose_le (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan ρ.transpose hρ.transpose r hr ≤ kyFan ρ hρ r hr := by
  obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect ρ.transpose hρ.transpose r hr
  have hP1t : ((1 : Mat n) - P.transpose).PosSemidef := by
    simpa only [Matrix.transpose_sub, Matrix.transpose_one] using hP1.transpose
  have htrt : realTrace P.transpose ≤ r := by
    simpa only [realTrace, Matrix.trace_transpose] using htr.le
  have h := effect_le_kyFan ρ hρ r hr P.transpose hP.transpose hP1t htrt
  rwa [transpose_energy, hvalue] at h

/-- Transposition in the actual Born coefficient convention leaves every
Ky-Fan mass unchanged; the effect proof handles it explicitly. -/
theorem kyFan_transpose (ρ : Mat n) (hρ : ρ.PosSemidef)
    (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan ρ.transpose hρ.transpose r hr = kyFan ρ hρ r hr := by
  apply le_antisymm (kyFan_transpose_le ρ hρ r hr)
  have h := kyFan_transpose_le ρ.transpose hρ.transpose r hr
  simpa only [Matrix.transpose_transpose] using h

end Transpose

/-- Exact nonzero-Schmidt-mass correspondence in the paper's coefficient
convention, including the transpose on the second marginal. -/
theorem kyFan_actual_marginals (A : Matrix Q (Fin d) ℂ) (r : ℕ)
    (hrQ : r ≤ Fintype.card Q) (hrd : r ≤ d) :
    kyFan (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrQ =
      kyFan (A.conjTranspose * A).transpose
        (Matrix.posSemidef_conjTranspose_mul_self A).transpose r (by simpa using hrd) := by
  exact (kyFan_gram_eq A r hrQ hrd).trans
    (kyFan_transpose _ (Matrix.posSemidef_conjTranspose_mul_self A) r (by simpa using hrd)).symm

section Reindex

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
theorem realTrace_submatrix_equiv (P : Mat n) (e : m ≃ n) :
    realTrace (P.submatrix e e) = realTrace P := by
  unfold realTrace Matrix.trace
  congr 1
  exact e.sum_comp (fun i => P i i)

private theorem kyFan_le_submatrix_equiv (ρ : Mat n) (hρ : ρ.PosSemidef)
    (e : m ≃ n) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan ρ hρ r hr ≤ kyFan (ρ.submatrix e e) (hρ.submatrix e) r
      (by simpa only [Fintype.card_congr e] using hr) := by
  obtain ⟨P, hP, hP1, htr, hvalue⟩ := kyFan_attained_effect ρ hρ r hr
  have hPe : ((1 : Mat m) - P.submatrix e e).PosSemidef := by
    simpa only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_one_equiv] using hP1.submatrix e
  have htre : realTrace (P.submatrix e e) ≤ r := by
    rw [realTrace_submatrix_equiv]
    exact htr.le
  have h := effect_le_kyFan (ρ.submatrix e e) (hρ.submatrix e) r
    (by simpa only [Fintype.card_congr e] using hr) (P.submatrix e e)
    (hP.submatrix e) hPe htre
  rw [Matrix.submatrix_mul_equiv, realTrace_submatrix_equiv, hvalue] at h
  exact h

/-- Variational invariance under an actual basis equivalence. No ordering
or eigenvalue-list reindexing assertion is assumed. -/
theorem kyFan_submatrix_equiv (ρ : Mat n) (hρ : ρ.PosSemidef)
    (e : m ≃ n) (r : ℕ) (hr : r ≤ Fintype.card n) :
    kyFan (ρ.submatrix e e) (hρ.submatrix e) r
      (by simpa only [Fintype.card_congr e] using hr) = kyFan ρ hρ r hr := by
  apply le_antisymm
  · have h := kyFan_le_submatrix_equiv (ρ.submatrix e e) (hρ.submatrix e) e.symm r
      (by simpa only [Fintype.card_congr e] using hr)
    simpa only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply,
      Matrix.submatrix_id_id] using h
  · exact kyFan_le_submatrix_equiv ρ hρ e r hr

/-- The Gram correspondence is valid for all finite rectangular coefficient
matrices, including the product-index bases used by the circuit itself. -/
theorem kyFan_gram_eq_finite (A : Matrix m n ℂ) (r : ℕ)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) :
    kyFan (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrm =
      kyFan (A.conjTranspose * A) (Matrix.posSemidef_conjTranspose_mul_self A) r hrn := by
  let e := (Fintype.equivFin n).symm
  let A' : Matrix m (Fin (Fintype.card n)) ℂ := A.submatrix id e
  have hleft : A' * A'.conjTranspose = A * A.conjTranspose := by
    simp only [A', Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id]
  have hright : A'.conjTranspose * A' = (A.conjTranspose * A).submatrix e e := by
    simp only [A', Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv A.conjTranspose A e (Equiv.refl m) e
  have h := kyFan_gram_eq A' r hrm hrn
  have h' : kyFan (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrm =
      kyFan ((A.conjTranspose * A).submatrix e e)
        ((Matrix.posSemidef_conjTranspose_mul_self A).submatrix e) r
        (by simpa only [Fintype.card_congr e] using hrn) := by
    simpa only [hleft, hright] using h
  exact h'.trans (kyFan_submatrix_equiv _ (Matrix.posSemidef_conjTranspose_mul_self A) e r hrn)

theorem kyFan_actual_marginals_finite (A : Matrix m n ℂ) (r : ℕ)
    (hrm : r ≤ Fintype.card m) (hrn : r ≤ Fintype.card n) :
    kyFan (A * A.conjTranspose) (Matrix.posSemidef_self_mul_conjTranspose A) r hrm =
      kyFan (A.conjTranspose * A).transpose
        (Matrix.posSemidef_conjTranspose_mul_self A).transpose r hrn := by
  exact (kyFan_gram_eq_finite A r hrm hrn).trans
    (kyFan_transpose _ (Matrix.posSemidef_conjTranspose_mul_self A) r hrn).symm

end Reindex

end Research.QuantumKyFanTransport
