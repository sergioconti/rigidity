import Sobolev.DeGiorgi.BallExtension.SmoothApproximation

/- This file is derived from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE` and `LICENSE`).
Modified for the rigidity project:
* 2026-10-02 (port to Mathlib v4.34.1): module names `DeGiorgi.*` -> `Sobolev.DeGiorgi.*`; proof of
  `aestronglyMeasurable_unitBallExtension` moved into new lemma in `RoughInput.lean`.
-/

/-!
# Chapter 02: Ball Extension

This file collects the main extension estimates built from the core, geometry,
rough-input, and smooth-approximation layers.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

-- === Main extension estimates ===
-- Pre-compiled in the geometry file where PiLp instance synthesis is already resolved.

/-- AEStronglyMeasurable for unitBallExtension of rough u.
Uses measurable representative + ae_eq transfer (see `aestronglyMeasurable_unitBallExtension_of_aesm`). -/
theorem aestronglyMeasurable_unitBallExtension_of_memLp
    {p : ℝ≥0∞} {u : E → ℝ}
    (hu : MemLp u p (volume.restrict (Metric.ball (0 : E) 1))) :
    AEStronglyMeasurable (unitBallExtension (d := d) u) volume :=
  aestronglyMeasurable_unitBallExtension_of_aesm hu.aestronglyMeasurable

end DeGiorgi
