/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Showcase: the main theorems, stated in plain Mathlib

This file imports **only Mathlib**. It contains short, self-contained definitions and the
statements of the main results in simplified form  as propositions
(`def ...Statement : Prop`). The proofs are in `Showcase/Proofs.lean`, which derives these
as corollaries of the theorems of the `Rigidity` library and prints the axioms used.

A reader who wants to check *what* has been proved should focus on this file: none of the
library's own definitions (weak derivatives, Sobolev spaces, uniformly Lipschitz sets, ...) appear
here. Everything is phrased for maps `u : ℝⁿ → ℝⁿ` (or `ℝⁿ → ℝ`) that are classically
differentiable, with Jacobian matrix `jac u x`, Frobenius norm `frob` and Lebesgue (lower)
integrals `∫⁻`, on bounded Lipschitz domains in the usual sense (`IsLipschitzDomain`).

* `KornStatement`: Korn's inequality (Theorem 2.1 of the notes) for `1 < p < ∞` on every
  connected bounded Lipschitz domain `Ω ⊆ ℝⁿ`, with a skew-symmetric matrix `A`;
* `FJMStatement`: geometric rigidity (Theorem 3.1, Friesecke–James–Müller) for `1 < p < ∞` on
  every connected bounded Lipschitz domain, with a rotation `R ∈ SO(n)`;
* `WeightedPoincareStatement`: the weighted Poincaré inequality (Theorem 2.9)
  `∫_Ω |u - b|^p ≤ C ∫_Ω dist^p(x, ∂Ω) |Du|^p` for `1 ≤ p < ∞` on every connected bounded
  Lipschitz domain;
* `CalderonZygmundStatement`: the Calderón–Zygmund estimate (Theorem 2.6)
  `‖∂ᵢ∂ⱼφ‖_{L^p} ≤ C ‖Δφ‖_{L^p}` for `φ ∈ C^∞_c(ℝⁿ)` and `1 < p < ∞`;
* `KornL1CounterexampleStatement`, `FJML1CounterexampleStatement`: Korn's inequality and the
  geometric rigidity estimate fail for `p = 1` in every dimension `n ≥ 2` (Section 4 of the notes),
  even for smooth maps on the unit cube and with all matrices `A`.

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, with Lebesgue measure `volume`.
* For a real exponent `p`, `t ^ p` is the real power `Real.rpow` (for `t ≥ 0` the usual one).
* Integrals are lower Lebesgue integrals `∫⁻` of nonnegative functions with values in `[0, ∞]`
  (`ENNReal.ofReal` maps a real number `t` to `max t 0 ∈ [0, ∞)`). This avoids integrability
  hypotheses: if the right-hand side of an inequality is `∞`, the inequality holds trivially; if it
  is finite, the inequality says in particular that the left-hand side is finite. In
  `CalderonZygmundStatement` the inequality is stated for `p`-th powers, `∫ |∂ᵢ∂ⱼφ|^p ≤ C ∫ |Δφ|^p`.
* In `KornStatement`, `FJMStatement` and `WeightedPoincareStatement` the maps are only assumed to
  be `C¹` in the **open** set `Ω`: no regularity up to the boundary is assumed. `FJMStatement`
  and `WeightedPoincareStatement` need no integrability hypothesis; `KornStatement` assumes
  `∫_Ω |Du|^p < ∞` (see there).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace Showcase

variable {n : ℕ}

/-- The Jacobian matrix of `u : ℝⁿ → ℝⁿ` at `x`: the entry `(i, j)` is `∂ⱼ uᵢ(x)`, the `i`-th
component of the derivative `Du(x)` applied to the `j`-th standard basis vector `eⱼ`.
(If `u` is not differentiable at `x`, then `fderiv ℝ u x = 0` by convention.) -/
noncomputable def jac (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ u x (EuclideanSpace.single j 1) i

/-- The Frobenius (Euclidean) norm of a square matrix, `|M| = (∑ᵢ ∑ⱼ Mᵢⱼ²)^{1/2}`. -/
noncomputable def frob (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  √(∑ i, ∑ j, M i j ^ 2)

/-- The distance of a matrix `M` to the set `SO(n)` of rotations
(`Matrix.specialOrthogonalGroup`: matrices `R` with `Rᵀ R = 1` and `det R = 1`),
measured in the Frobenius norm: `dist(M, SO(n)) = inf_{R ∈ SO(n)} |M - R|`. -/
noncomputable def distSO (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ R : Matrix.specialOrthogonalGroup (Fin n) ℝ, frob (M - (R : Matrix (Fin n) (Fin n) ℝ))

/-- The symmetric part `(M + Mᵀ)/2` of a square matrix. For `M = jac u x` this is the
linearized strain `e(u)(x)`. -/
noncomputable def symm (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + M.transpose)

/-- The open cube `(a₁, a₁ + r) × ⋯ × (aₙ, aₙ + r)` in `ℝⁿ` with lower corner `a` and side
length `r`. -/
def openCube (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i, a i < y i ∧ y i < a i + r}

/-- `Ω ⊆ ℝⁿ` is a bounded **Lipschitz domain**: `Ω` is open and bounded, and near each of its
boundary points it is the region below the graph of a Lipschitz function. Precisely, for every
`x ∈ ∂Ω` there are a radius `r > 0`, a unit vector `ν` (the "vertical" direction at `x`) and a
Lipschitz function `g : ℝⁿ → ℝ` such that inside the ball `B_r(x)`
`Ω = {y : ⟪ν, y⟫ < g(y - ⟪ν, y⟫ ν)}`.
Here `y - ⟪ν, y⟫ ν` is the orthogonal projection of `y` onto the hyperplane `ν^⊥`, so `g` is in
effect a Lipschitz function of `n - 1` variables, and `∂Ω ∩ B_r(x)` is its graph over `ν^⊥`
(the usual graph over a hyperplane, in coordinates rotated so that `ν` is the last basis vector).
The word "domain" does not include connectedness, which is assumed separately where needed. -/
def IsLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
  ∀ x ∈ frontier Ω, ∃ r > 0, ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, (∃ L, LipschitzWith L g) ∧
      Metric.ball x r ∩ Ω =
        Metric.ball x r ∩ {y | inner ℝ ν y < g (y - inner ℝ ν y • ν)}

/-- The second partial derivative `∂ᵢ∂ⱼφ(x)` of `φ : ℝⁿ → ℝ`: the derivative in direction `eᵢ`
of the partial derivative `∂ⱼφ = Dφ(·) eⱼ`. The Laplacian is `Δφ = ∑ₖ ∂ₖ∂ₖφ`. -/
noncomputable def secondPartial (φ : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- **Korn's inequality** (Theorem 2.1 of the notes, `1 < p < ∞`).

For every dimension `n`, every exponent `1 < p < ∞` and every connected bounded Lipschitz domain
`Ω ⊆ ℝⁿ` there is a constant `C` such that for every `u : ℝⁿ → ℝⁿ` which is `C¹` in `Ω` with
`∫_Ω |Du|^p < ∞` there is a skew-symmetric matrix `A` with
`∫_Ω |Du - A|^p ≤ C ∫_Ω |(Du + Duᵀ)/2|^p`.

The hypothesis `∫_Ω |Du|^p < ∞` means `u ∈ W^{1,p}(Ω)`, the setting of the notes (`u ∈ L^p(Ω)`
then follows from the Poincaré inequality and is not assumed). -/
def KornStatement : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
    IsLipschitzDomain Ω → IsConnected Ω → ∃ C : ℝ, 0 < C ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 u Ω → ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x) ^ p) < ⊤ →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧
        ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x - A) ^ p) ≤
          ENNReal.ofReal C * ∫⁻ x in Ω, ENNReal.ofReal (frob (symm (jac u x)) ^ p)

/-- **Geometric rigidity** (Theorem 3.1 of the notes, Friesecke–James–Müller, `1 < p < ∞`).

For every dimension `n`, every exponent `1 < p < ∞` and every connected bounded Lipschitz domain
`Ω ⊆ ℝⁿ` there is a constant `C` such that for every `u : ℝⁿ → ℝⁿ` which is `C¹` in `Ω` there is
a rotation `R ∈ SO(n)` with `∫_Ω |Du - R|^p ≤ C ∫_Ω dist^p(Du, SO(n))`.

No integrability is assumed: if the right-hand side is finite, then `Du ∈ L^p(Ω)`, since
`|Du| ≤ dist(Du, SO(n)) + √n` and `Ω` is bounded. (That `R` can be taken to be a rotation, and
not just an arbitrary matrix, is the remark after Theorem 3.1 of the notes.) -/
def FJMStatement : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
    IsLipschitzDomain Ω → IsConnected Ω → ∃ C : ℝ, 0 < C ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 u Ω →
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x - R) ^ p) ≤
          ENNReal.ofReal C * ∫⁻ x in Ω, ENNReal.ofReal (distSO (jac u x) ^ p)

/-- **Weighted Poincaré inequality** (Theorem 2.9 of the notes).

For every dimension `n`, every exponent `1 ≤ p < ∞` and every connected bounded Lipschitz domain
`Ω ⊆ ℝⁿ` there is a constant `C` such that for every `u : ℝⁿ → ℝ` which is `C¹` in `Ω` there is
a constant `b ∈ ℝ` with `∫_Ω |u - b|^p ≤ C ∫_Ω dist^p(x, ∂Ω) |Du(x)|^p dx`.
Here ‖fderiv ℝ u x‖ is the operator norm of the derivative Du(x) : ℝⁿ → ℝ, which equals the 
Euclidean length |∇u(x)| of the gradient. No integrability is assumed: the weight `dist(x, ∂Ω)` 
vanishes at the boundary, and the right-hand side may be finite even if `∫_Ω |Du|^p = ∞`. -/
def WeightedPoincareStatement : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 ≤ p → ∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
    IsLipschitzDomain Ω → IsConnected Ω → ∃ C : ℝ, 0 < C ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 1 u Ω →
      ∃ b : ℝ, ∫⁻ x in Ω, ENNReal.ofReal (|u x - b| ^ p) ≤
        ENNReal.ofReal C *
          ∫⁻ x in Ω, ENNReal.ofReal ((Metric.infDist x (frontier Ω) * ‖fderiv ℝ u x‖) ^ p)

/-- **The Calderón–Zygmund estimate** (Theorem 2.6 of the notes, for the second derivatives of
the Newtonian potential, in the form `‖∂ᵢ∂ⱼφ‖_{L^p} ≤ C ‖Δφ‖_{L^p}`).

For every dimension `n` and every exponent `1 < p < ∞` there is a constant `C` such that for every
`φ : ℝⁿ → ℝ` which is `C^∞` with compact support and all `i, j` one has
`∫_{ℝⁿ} |∂ᵢ∂ⱼφ|^p ≤ C ∫_{ℝⁿ} |Δφ|^p` (`secondPartial`, `Δφ = ∑ₖ ∂ₖ∂ₖφ`), that is,
`‖∂ᵢ∂ⱼφ‖_{L^p} ≤ C^{1/p} ‖Δφ‖_{L^p}`. -/
def CalderonZygmundStatement : Prop :=
  ∀ (n : ℕ) (p : ℝ), 1 < p → ∃ C : ℝ, 0 < C ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ i j : Fin n,
      ∫⁻ x, ENNReal.ofReal (|secondPartial φ i j x| ^ p) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|∑ k, secondPartial φ k k x| ^ p)

/-- **Korn's inequality fails for `p = 1`** (Section 4 of the notes: counterexample built from a
laminate).

For every dimension `n ≥ 2` and every constant `C` there is a smooth map `u : ℝⁿ → ℝⁿ` such that
on the unit cube `Q = (0, 1)ⁿ` one has `C ∫_Q |(Du + Duᵀ)/2| < ∫_Q |Du - A|` for **every**
matrix `A`. -/
def KornL1CounterexampleStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ,
    ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ u ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C * ∫⁻ x in openCube 0 1, ENNReal.ofReal (frob (symm (jac u x))) <
        ∫⁻ x in openCube 0 1, ENNReal.ofReal (frob (jac u x - A))

/-- **Geometric rigidity fails for `p = 1`** (obtained from the counterexample to Korn's
inequality by linearization, `v(x) = x + ε u(x)`).

For every dimension `n ≥ 2` and every constant `C` there is a smooth map `v : ℝⁿ → ℝⁿ` such that
on the unit cube `Q = (0, 1)ⁿ` one has `C ∫_Q dist(Dv, SO(n)) < ∫_Q |Dv - A|` for **every**
matrix `A`. -/
def FJML1CounterexampleStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ,
    ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ v ∧
    ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C * ∫⁻ x in openCube 0 1, ENNReal.ofReal (distSO (jac v x)) <
        ∫⁻ x in openCube 0 1, ENNReal.ofReal (frob (jac v x - A))

end Showcase
