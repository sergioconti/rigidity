/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornAffineLp
import Rigidity.FJMAffine
import Rigidity.CZExtension
import Rigidity.Truncation
import Rigidity.Liouville2
import Sobolev.WeightedPoincareSobolev
import Showcase.Proofs

/-!
# Main results

This file collects the main theorems of the library in their strongest form: on uniformly
Lipschitz domains the constants depend only on the dimension, on `p` and on the Lipschitz
constants `(L, R)` of the domain (Theorem A.2 of the notes), not on the domain itself.

The definitions used in the statements are restated here, and each restatement is checked by
`rfl` to coincide with the one of the library, so that a reader only needs this file to know what
has been proved. Each theorem is proved by the corresponding library theorem; the axioms used are
printed at the end.

The last section, "Counterexamples for `p = 1` and `p = ∞`", states the failure of Korn's
inequality and of geometric rigidity for `p = 1` and for `p = ∞` (Section 4 of the notes) for
smooth maps on the unit cube, with Mathlib's `L^p` norm `eLpNorm`; these two statements use the
elementary definitions of `Showcase/Statements.lean` (imported here) instead of restatements, and
are proved in `Showcase/Proofs.lean`.

Notation: `E n = ℝⁿ`; a matrix field `G i j x` is the weak derivative `∂ᵢ uⱼ`, so `Du(x)` has
entries `(Du)ⱼᵢ = G i j x`; `|M| = (∑ᵢⱼ Mᵢⱼ²)^{1/2}` is the Frobenius norm.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace MainResults

/-! ### Definitions -/

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem E_eq : E = Rigidity.E := rfl

/-- The chart condition at scale `ε`: at every boundary point `x` of `Ω` there are a unit vector
`ν` and an `L`-Lipschitz function `f`, constant along `ν`, such that in `B_ε(x)` the set `Ω` is
the subgraph `{y : ⟪ν, y⟫ < f y}`. -/
def LipschitzCharts {d : ℕ} (L : ℝ≥0) (ε : ℝ) (Ω : Set (E d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (ν : E d) (f : E d → ℝ), ‖ν‖ = 1 ∧ LipschitzWith L f ∧
      (∀ y (t : ℝ), f (y + t • ν) = f y) ∧
      ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y}

theorem lipschitzCharts_eq : @LipschitzCharts = @Sobolev.LipschitzCharts := rfl

/-- `Ω` is an `(L, R)`-Lipschitz set (Definition A.1 of the notes, Appendix "Uniformly Lipschitz
domains"): `Ω` is open and there is `ε > 0` such that `|x - y| < R ε` for all `x, y ∈ Ω` and, at
every boundary point `x`, in `B_ε(x)` the set `Ω` is the subgraph `{⟪ν, y⟫ < f y}` of an
`L`-Lipschitz function `f` constant along the unit vector `ν` (`LipschitzCharts`). Every bounded
Lipschitz domain is `(L, R)`-Lipschitz for some `L`, `R`; an `(L, R)`-Lipschitz set is bounded,
and if it is nonempty (and `d ≥ 1`) necessarily `L, R > 0`. -/
def IsLipschitzSet {d : ℕ} (L : ℝ≥0) (R : ℝ) (Ω : Set (E d)) : Prop :=
  IsOpen Ω ∧ ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < R * ε) ∧ LipschitzCharts L ε Ω

theorem isLipschitzSet_eq : @IsLipschitzSet = @Sobolev.IsLipschitzSet := rfl

/-- `g` is the weak partial derivative `∂ᵢ f` in `Ω`: `∫_Ω f ∂ᵢφ = -∫_Ω g φ` for every
`φ ∈ C_c^∞(ℝⁿ)` with support in `Ω`. -/
def HasWeakPartialDeriv {d : ℕ} (i : Fin d) (g f : E d → ℝ) (Ω : Set (E d)) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x in Ω, g x * φ x

theorem hasWeakPartialDeriv_eq : @HasWeakPartialDeriv = @DeGiorgi.HasWeakPartialDeriv := rfl

/-- A linear map `Q` of `ℝⁿ` is a rotation, `Q ∈ SO(n)`: it preserves the norm and `det Q = 1`. -/
def IsRotation {n : ℕ} (Q : E n →L[ℝ] E n) : Prop :=
  (∀ v, ‖Q v‖ = ‖v‖) ∧ LinearMap.det (Q : E n →ₗ[ℝ] E n) = 1

theorem isRotation_eq : @IsRotation = @Rigidity.IsRotation := rfl

/-- The Frobenius norm `|A| = (∑ᵢ |A eᵢ|²)^{1/2}` of a linear map of `ℝⁿ`. -/
def fnorm {n : ℕ} (A : E n →L[ℝ] E n) : ℝ :=
  √(∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2)

theorem fnorm_eq : @fnorm = @Rigidity.fnorm := rfl

/-- The Frobenius distance `dist(F, SO(n)) = inf_{Q ∈ SO(n)} |F - Q|`. -/
def distSO {n : ℕ} (F : E n →L[ℝ] E n) : ℝ :=
  ⨅ Q : {Q : E n →L[ℝ] E n // IsRotation Q}, fnorm (F - Q.1)

theorem distSO_eq : @distSO = @Rigidity.distSO := rfl

/-- The gradient `Du(x)` as a linear map: the matrix `(G i j x)ⱼᵢ` in the standard basis, so that
`Du(x) eᵢ = ∂ᵢ u(x)`. -/
def jacL {n : ℕ} (G : Fin n → Fin n → E n → ℝ) (x : E n) : E n →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Matrix.of fun j i => G i j x))

theorem jacL_eq : @jacL = @Rigidity.TruncationSO.jacL := rfl

/-- The Frobenius norm `|Du|(x) = (∑ᵢ ∑ⱼ G i j x ²)^{1/2}` of a matrix field. -/
def matNorm {n m : ℕ} (G : Fin n → Fin m → E n → ℝ) (x : E n) : ℝ :=
  √(∑ i, ∑ j, G i j x ^ 2)

theorem matNorm_eq : @matNorm = @Rigidity.Truncation.matNorm := rfl

/-- `F` is weakly curl-free in `U`: `∫_U Fᵢ ∂ⱼφ = ∫_U Fⱼ ∂ᵢφ` for all `φ ∈ C_c^∞` with support
in `U`. -/
def CurlFree {n : ℕ} (U : Set (E n)) (F : Fin n → E n → ℝ) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i j, ∫ x in U, F i x * fderiv ℝ φ x (EuclideanSpace.single j 1) =
      ∫ x in U, F j x * fderiv ℝ φ x (EuclideanSpace.single i 1)

theorem curlFree_eq : @CurlFree = @Rigidity.CZ.CurlFree := rfl

/-- `F` is weakly divergence-free in `U`: `∫_U ∑ᵢ Fᵢ ∂ᵢφ = 0` for all `φ ∈ C_c^∞` with support
in `U`. -/
def DivFree {n : ℕ} (U : Set (E n)) (F : Fin n → E n → ℝ) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x in U, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1) = 0

theorem divFree_eq : @DivFree = @Rigidity.CZ.DivFree := rfl

/-! ### Theorems -/

/-- **Korn's inequality** (Theorem 2.1 of the notes, with the uniform constant of Theorem A.2),
`1 < p < ∞`. For every connected `(L, R)`-Lipschitz `Ω ⊂ ℝⁿ` and `u ∈ W^{1,p}(Ω; ℝⁿ)` there are a
skew-symmetric `A` and `b ∈ ℝⁿ` with
`∫_Ω |u - (Ax + b)|^p ≤ C (diam Ω)^p ∫_Ω |Eu|^p` and `∫_Ω |Du - A|^p ≤ C ∫_Ω |Eu|^p`,
`Eu = (Du + Duᵀ)/2`, `C = C(n, p, L, R)`. -/
theorem korn {n : ℕ} [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : Set (E n), IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        ∃ (A : Fin n → Fin n → ℝ) (b : E n), (∀ i j, A j i = -A i j) ∧
          ∫ x in Ω, (∑ j, (u x j - (∑ i, A i j * x i + b j)) ^ 2) ^ (p / 2) ≤
            C * diam Ω ^ p * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) ∧
          ∫ x in Ω, (∑ i, ∑ j, (G i j x - A i j) ^ 2) ^ (p / 2) ≤
            C * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) :=
  Rigidity.KornProof.korn_affine_Lp L R hp

/-- **Geometric rigidity** (Theorem 3.1 of the notes, Friesecke–James–Müller, with the affine form
of the remark after it and the uniform constant of Theorem A.2), `1 < p < ∞`. For every connected
`(L, R)`-Lipschitz `Ω ⊂ ℝⁿ` and `u ∈ W^{1,p}(Ω; ℝⁿ)` there are `Q ∈ SO(n)` and `b ∈ ℝⁿ` with
`∫_Ω |u - (Qx + b)|^p ≤ C (diam Ω)^p ∫_Ω dist^p(Du, SO(n))` and
`∫_Ω |Du - Q|^p ≤ C ∫_Ω dist^p(Du, SO(n))`, `C = C(n, p, L, R)`. -/
theorem fjm {n : ℕ} [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : Set (E n), IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → E n) (G : Fin n → Fin n → E n → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        ∃ Q : E n →L[ℝ] E n, IsRotation Q ∧ ∃ b : E n,
          ∫ x in Ω, ‖u x - (Q x + b)‖ ^ p ≤
            C * diam Ω ^ p * ∫ x in Ω, distSO (jacL G x) ^ p ∧
          ∫ x in Ω, fnorm (jacL G x - Q) ^ p ≤ C * ∫ x in Ω, distSO (jacL G x) ^ p :=
  Rigidity.FJMAffine.fjm_affine_Lp L R hp

/-- **Weighted Poincaré inequality** (Theorem 2.9 of the notes, with the uniform constant of
Theorem A.2), `1 ≤ p < ∞`. For every connected `(L, R)`-Lipschitz `Ω ⊂ ℝⁿ` and
`u ∈ W^{1,p}_loc(Ω)` with weak gradient `G` there is `α ∈ ℝ` with
`∫_Ω |u - α|^p ≤ C ∫_Ω dist^p(x, ∂Ω) |Du|^p`, `C = C(n, p, L, R)` (both sides may be infinite). -/
theorem weighted_poincare {n : ℕ} [NeZero n] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ω : Set (E n), IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E n → ℝ) (G : E n → E n),
        (∀ K, IsCompact K → K ⊆ Ω → MemLp u (ENNReal.ofReal p) (volume.restrict K)) →
        (∀ K, IsCompact K → K ⊆ Ω → ∀ i,
          MemLp (fun x => G x i) (ENNReal.ofReal p) (volume.restrict K)) →
        (∀ i, HasWeakPartialDeriv i (fun x => G x i) u Ω) →
        ∃ α : ℝ, ∫⁻ x in Ω, ‖u x - α‖ₑ ^ p ≤ ENNReal.ofReal C *
          ∫⁻ x in Ω, ENNReal.ofReal (infDist x (frontier Ω)) ^ p * ‖G x‖ₑ ^ p := by
  refine ⟨(Sobolev.weightedPoincareConst n p (max L 1) R).toReal, ENNReal.toReal_nonneg,
    fun Ω hΩ hc u G hu hG hw => ?_⟩
  rw [ENNReal.ofReal_toReal (Sobolev.weightedPoincareConst_ne_top hp)]
  exact Sobolev.weighted_poincare_sobolev hΩ hc hp hu hG hw

/-- **Calderón–Zygmund estimate: `L^p` boundedness of the Helmholtz projection** (Theorem 2.6 of
the notes), `1 < p < ∞`. Every `f ∈ L^p(ℝⁿ; ℝⁿ)` splits as `f = G + (f - G)` with `G ∈ L^p`
weakly curl-free, `f - G` weakly divergence-free, and `‖|G|₁‖_{L^p} ≤ C ‖|f|₁‖_{L^p}`,
`|v|₁ = ∑ᵢ |vᵢ|`, `C = C(n, p)`. Equivalently (writing `G = D(div(N ∗ f))`, `N` the fundamental
solution of the Laplacian), `L^p` bounds for `D²(N ∗ g)`. -/
theorem helmholtz_Lp {n : ℕ} [NeZero n] {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin n → E n → ℝ, (∀ i, MemLp (f i) (ENNReal.ofReal p)) →
      ∃ G : Fin n → E n → ℝ, (∀ i, MemLp (G i) (ENNReal.ofReal p)) ∧ CurlFree univ G ∧
        DivFree univ (fun i x => G i x - f i x) ∧
        eLpNorm (fun x => ∑ i, |G i x|) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C * eLpNorm (fun x => ∑ i, |f i x|) (ENNReal.ofReal p) volume := by
  refine ⟨Rigidity.CZ.czConst n p, Rigidity.CZ.czConst_nonneg hp, fun f hf => ?_⟩
  obtain ⟨G, hG, hcurl, hdiv, hle, -⟩ :=
    Rigidity.CZ.exists_czField hp (fun i => (hf i).aestronglyMeasurable) hf
  exact ⟨G, hG, hcurl, hdiv, hle⟩

/-- **Lipschitz truncation** (Theorem 3.8 of the notes), `1 ≤ p < ∞`, for `Ω = ℝⁿ` or `Ω` an open
cube. For `u ∈ W^{1,p}(Ω; ℝᵐ)` and `λ > 0` there is a `Cλ`-Lipschitz `v : ℝⁿ → ℝᵐ` with
`|{u ≠ v} ∩ Ω| ≤ C λ^{-p} ∫_{Ω ∩ {|Du| > λ}} |Du|^p` and
`∫_Ω |Du - Dv|^p ≤ C ∫_{Ω ∩ {|Du| > λ}} |Du|^p`, `C = C(n, m, p)`. -/
theorem lipschitz_truncation {n m : ℕ} [NeZero n] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E n),
      (Ω = univ ∨ ∃ c : E n, ∃ s : ℝ, 0 < s ∧ Ω = {y | ∀ i, |y i - c i| < s}) →
      ∀ (u : E n → E m) (G : Fin n → Fin m → E n → ℝ),
      (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
      (∀ i j, HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
      ∀ lam : ℝ, 0 < lam →
      ∃ v : E n → E m, LipschitzWith (Real.toNNReal (C * lam)) v ∧
        volume {x | x ∈ Ω ∧ u x ≠ v x} ≤
          ENNReal.ofReal (C / lam ^ p * ∫ x in Ω ∩ {x | lam < matNorm G x}, matNorm G x ^ p) ∧
        ∫⁻ x in Ω, ENNReal.ofReal (matNorm (fun i j y =>
            G i j y - fderiv ℝ (fun z => v z j) y (EuclideanSpace.single i 1)) x ^ p) ≤
          ENNReal.ofReal (C * ∫ x in Ω ∩ {x | lam < matNorm G x}, matNorm G x ^ p) :=
  Rigidity.Truncation.lipschitz_truncation_vec hp

/-- **Liouville's theorem** (Theorems 1.1 and 3.5 of the notes), for `u ∈ W^{1,∞}_loc`: if `Ω` is
open and connected, `u` is locally Lipschitz in `Ω` and `Du ∈ SO(n)` a.e. in `Ω`, then `u` is
affine with a rotation as gradient: `u y = u x₀ + Q (y - x₀)` on `Ω`, `Q = Du(x₀) ∈ SO(n)`. -/
theorem liouville {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u : E n → E n} (hu : LocallyLipschitzOn Ω u)
    (hrot : ∀ᵐ x ∂(volume.restrict Ω), IsRotation (fderiv ℝ u x)) {x₀ : E n} (hx₀ : x₀ ∈ Ω) :
    IsRotation (fderiv ℝ u x₀) ∧ ∀ y ∈ Ω, u y = u x₀ + fderiv ℝ u x₀ (y - x₀) :=
  Rigidity.liouville2_affine hΩ hΩc hu hrot hx₀

/-! ### Counterexamples for `p = 1` and `p = ∞`

The statements use the elementary definitions of `Showcase/Statements.lean`: the Jacobian matrix
`Showcase.jac u x` (entries `∂ⱼ uᵢ(x)`), the Frobenius norm `Showcase.frob`, the symmetric part
`Showcase.symm M = (M + Mᵀ)/2`, the distance `Showcase.distSO M` of a matrix to `SO(n)` (not to be
confused with `MainResults.distSO` above, for linear maps) and the open cube
`Showcase.openCube 0 1 = (0, 1)ⁿ`. `eLpNorm f p μ` is Mathlib's `L^p` norm; for `p = ⊤ = ∞` it is
the essential supremum. The proofs are in `Showcase/Proofs.lean`. -/

/-- **Korn's inequality fails for `p = 1` and for `p = ∞`** (Section 4 of the notes:
counterexamples built from a laminate for `p = 1` and from a logarithmic profile for `p = ∞`).
For every dimension `n ≥ 2`, `p ∈ {1, ∞}` and every constant `C` there is a smooth map
`u : ℝⁿ → ℝⁿ` such that on the unit cube `Q = (0, 1)ⁿ` one has
`C ‖(Du + Duᵀ)/2‖_{L^p(Q)} < ‖Du - A‖_{L^p(Q)}` for **every** matrix `A`. -/
theorem korn_counterexample {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : p = 1 ∨ p = ⊤) (C : ℝ) :
    ∃ u : E n → E n, ContDiff ℝ ∞ u ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C * eLpNorm (fun x => Showcase.frob (Showcase.symm (Showcase.jac u x))) p
          (volume.restrict (Showcase.openCube 0 1)) <
        eLpNorm (fun x => Showcase.frob (Showcase.jac u x - A)) p
          (volume.restrict (Showcase.openCube 0 1)) :=
  Showcase.Proofs.korn_counterexample_Lp hn hp C

/-- **Geometric rigidity fails for `p = 1` and for `p = ∞`** (Section 4 of the notes: for `p = 1`
obtained from the counterexample to Korn's inequality by linearization, `v(x) = x + ε u(x)`; for
`p = ∞` a logarithmic spiral). For every dimension `n ≥ 2`, `p ∈ {1, ∞}` and every constant `C`
there is a smooth map `v : ℝⁿ → ℝⁿ` such that on the unit cube `Q = (0, 1)ⁿ` one has
`C ‖dist(Dv, SO(n))‖_{L^p(Q)} < ‖Dv - A‖_{L^p(Q)}` for **every** matrix `A`. -/
theorem fjm_counterexample {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : p = 1 ∨ p = ⊤) (C : ℝ) :
    ∃ v : E n → E n, ContDiff ℝ ∞ v ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C * eLpNorm (fun x => Showcase.distSO (Showcase.jac v x)) p
          (volume.restrict (Showcase.openCube 0 1)) <
        eLpNorm (fun x => Showcase.frob (Showcase.jac v x - A)) p
          (volume.restrict (Showcase.openCube 0 1)) :=
  Showcase.Proofs.fjm_counterexample_Lp hn hp C

end MainResults

/-! ### Axioms -/

#print axioms MainResults.E_eq
#print axioms MainResults.lipschitzCharts_eq
#print axioms MainResults.isLipschitzSet_eq
#print axioms MainResults.hasWeakPartialDeriv_eq
#print axioms MainResults.isRotation_eq
#print axioms MainResults.fnorm_eq
#print axioms MainResults.distSO_eq
#print axioms MainResults.jacL_eq
#print axioms MainResults.matNorm_eq
#print axioms MainResults.curlFree_eq
#print axioms MainResults.divFree_eq
#print axioms MainResults.korn
#print axioms MainResults.fjm
#print axioms MainResults.weighted_poincare
#print axioms MainResults.helmholtz_Lp
#print axioms MainResults.lipschitz_truncation
#print axioms MainResults.liouville
#print axioms MainResults.korn_counterexample
#print axioms MainResults.fjm_counterexample
