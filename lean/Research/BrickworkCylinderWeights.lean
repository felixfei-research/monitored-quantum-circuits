import Research.BrickworkCylinders

/-!
# Canonical contour weights agree on simultaneous physical cylinders

The positive-wall cylinder fixes precisely its actual endpoint spins. In
particular its negative gate inventory is independent of the chosen common
assignment in an intersection. This transfers the canonical wall exponent
to the physical tensor-network norm for that simultaneous assignment.
-/

namespace Research.BrickworkCylinderWeights

attribute [local instance] Classical.propDecidable

open Research.BrickworkGeometry Research.BrickworkFaces Research.BrickworkFaceRealization
open Research.BrickworkCoverage Research.BrickworkPaths Research.BrickworkCylinders
open Research.QuantumVertexRegister Research.TemporalCore

theorem minusEndpoints_eq_of_agreesOnWall {L T : ℕ} (σ₀ σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (h : agreesOnWall actualEnds W σ₀ σ) :
    minusEndpoints σ W = minusEndpoints σ₀ W := by
  have he := (agreesOnWall_iff_endpoints actualEnds W σ₀ σ).mp h
  ext v
  by_cases hv : v ∈ wallEndpoints actualEnds W
  · simp only [minusEndpoints, Finset.mem_filter, hv, true_and, he v hv]
  · simp [minusEndpoints, hv]

theorem minusGateVertices_eq_of_agreesOnWall {L T : ℕ} (σ₀ σ : RawVertex → Bool)
    (W : Finset (Edge L T)) (h : agreesOnWall actualEnds W σ₀ σ) :
    minusGateVertices σ W = minusGateVertices σ₀ W := by
  simp only [minusGateVertices, minusEndpoints_eq_of_agreesOnWall σ₀ σ W h]

theorem temporal_cylinder_agreesOnWall {n T : ℕ}
    (θ : GateIndex n T → Bool) (W : Finset (Edge (2 * n) T))
    (hW : W ∈ positiveWalls n T) (hθ : θ ∈ gateCylinder W) :
    agreesOnWall actualEnds W (gateExtension (canonicalSpin n T W)) (gateExtension θ) := by
  apply (agreesOnWall_iff_gate_endpoints _ _ W (positiveWalls_subset_inventory hW)).mpr
  exact (Finset.mem_filter.mp hθ).2

/-- Equality of the entire negative gate vertex sets, not only their
cardinalities, for any common physical gate assignment in the cylinder. -/
theorem temporal_cylinder_minusGateVertices_eq {n T : ℕ}
    (θ : GateIndex n T → Bool) (W : Finset (Edge (2 * n) T))
    (hW : W ∈ positiveWalls n T) (hθ : θ ∈ gateCylinder W) :
    minusGateVertices (gateExtension θ) W =
      minusGateVertices (gateExtension (canonicalSpin n T W)) W :=
  minusGateVertices_eq_of_agreesOnWall _ _ W (temporal_cylinder_agreesOnWall θ W hW hθ)

theorem temporal_cylinder_minusGateVertices_le {n T : ℕ}
    (θ : GateIndex n T → Bool) (W : Finset (Edge (2 * n) T))
    (hW : W ∈ positiveWalls n T) (hθ : θ ∈ gateCylinder W) :
    (minusGateVertices (gateExtension θ) W).card ≤ 3 * (physicalCrossings W).card := by
  rw [temporal_cylinder_minusGateVertices_eq θ W hW hθ]
  exact positiveWalls_minusGateVertices_le_three_real hW

end Research.BrickworkCylinderWeights
