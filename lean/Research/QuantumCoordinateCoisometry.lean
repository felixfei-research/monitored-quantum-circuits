import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin

/-!
# Concrete coordinate coisometries

An admissible finite output dimension is realized by selecting actual
orthogonal coordinate rows. No existence premise is required.
-/

namespace Research.QuantumCoordinateCoisometry

variable {d : ℕ}

noncomputable def coordinateEmbedding {A : Type*} [Fintype A] (hd : d ≤ Fintype.card A) : Fin d ↪ A :=
  (Fin.castLEEmb hd).trans (Fintype.equivFin A).symm.toEmbedding

noncomputable def coordinateCoisometry {A : Type*} [Fintype A] [DecidableEq A]
    (hd : d ≤ Fintype.card A) : Matrix (Fin d) A ℂ :=
  (1 : Matrix A A ℂ).submatrix (coordinateEmbedding hd) (Equiv.refl A)

theorem coordinateCoisometry_rows {A : Type*} [Fintype A] [DecidableEq A]
    (hd : d ≤ Fintype.card A) :
    coordinateCoisometry hd * (coordinateCoisometry hd).conjTranspose = 1 := by
  unfold coordinateCoisometry
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv, Matrix.one_mul,
    Matrix.submatrix_one _ (coordinateEmbedding hd).injective]

end Research.QuantumCoordinateCoisometry
