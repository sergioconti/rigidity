/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity
import Showcase.Statements

/-!
# Showcase: proofs of the statements in `Showcase/Statements.lean`

The statements of `Showcase/Statements.lean` (plain Mathlib) are derived here from the main
theorems of the library:

* `exists_isLipschitzSet` (the bridge, proved here): a bounded Lipschitz domain in the sense of
  `Showcase.IsLipschitzDomain` is a uniformly Lipschitz set `Sobolev.IsLipschitzSet L R Ω`
  (`Sobolev/LipschitzSet.lean`) for some constants `L`, `R`. The boundary `∂Ω` is compact, so
  finitely many of the charts `B_{rᵢ}(xᵢ)` cover it with the half balls `B_{rᵢ/2}(xᵢ)`; then
  `L = max Lᵢ`, `ε = min rᵢ/2` (the chart of `xᵢ`, restricted to `B_ε(x) ⊆ B_{rᵢ}(xᵢ)`, is a
  chart at `x ∈ B_{rᵢ/2}(xᵢ)`, with `f(y) = gᵢ(y - ⟪νᵢ, y⟫ νᵢ)`), and `R = (diam Ω + 1)/ε`;
* `Rigidity.KornProof.korn_eLpNorm` (`Rigidity/KornLp.lean`, Korn's inequality on
  `(L, R)`-Lipschitz sets for `u ∈ L¹_loc` with `Du ∈ L^p`) gives `KornStatement`;
* `Rigidity.FJMAffine.fjm_rotation_lintegral_Lp` (`Rigidity/FJMAffine.lean`, geometric rigidity
  with a rotation for `u ∈ W^{1,p}`) gives `FJMStatement`: if `∫ dist^p(Du, SO(n)) < ∞`, then
  `Du ∈ L^p` (`|Du| ≤ dist(Du, SO(n)) + √n`) and, by the Poincaré inequality
  `Sobolev.poincare_lipschitzSet_vector`, `u - a ∈ L^p` for a constant vector `a`;
* `Sobolev.weighted_poincare` (`Sobolev/WeightedPoincare.lean`, the weighted Poincaré inequality
  for `C¹` functions on connected `(L, R)`-Lipschitz sets, with the explicit constant
  `weightedPoincareConst n p (max L 1) R`) gives `WeightedPoincareStatement`;
* `Rigidity.CZ.helm_Lp` (`Rigidity/CZLp.lean`, the `L^p` bound for the Helmholtz projection
  `helm`, the orthogonal projection of `L²(ℝⁿ;ℝⁿ)` onto the closure of the gradients of test
  functions) gives `CalderonZygmundStatement`: the projection of `f = (Δφ) eⱼ` is `∇∂ⱼφ`
  (`helmV_lap`), since `∇∂ⱼφ` is the gradient of a test function and
  `∫ f · ∇η = ∫ ∇∂ⱼφ · ∇η` for all test functions `η` (integration by parts);
* `Rigidity.Laminate.exists_smooth_korn_L1_counterexample` (`Rigidity/LaminateSmooth.lean`) and
  `Rigidity.Laminate.exists_smooth_fjm_L1_counterexample` (`Rigidity/LaminateFJM.lean`) give
  `KornL1CounterexampleStatement` and `FJML1CounterexampleStatement`.

This file also proves the counterexamples for `p = 1` and for `p = ∞` with Mathlib's `L^p` norm
`eLpNorm` (`korn_counterexample_Lp`, `fjm_counterexample_Lp`; restated, with their axioms, in
`MainResults.lean`): for `p = ∞` from `Rigidity.Linfty.exists_smooth_korn_Linfty_counterexample`
and `Rigidity.Linfty.exists_smooth_fjm_Linfty_counterexample`
(`Rigidity/LinftyCounterexample.lean`). For `p = 1`, `eLpNorm f 1 μ = ∫⁻ |f|`. For `p = ∞`,
`eLpNorm f ∞ μ` is the essential supremum: the library theorems give pointwise bounds everywhere
and a point `x` of the open cube where `|Du(x) - A|` is large, hence (`Du` is continuous) a ball
of positive measure (`ofReal_lt_eLpNorm_top`).

The library theorems give constants `C(n, p, L, R)`; the constants of the showcase statements
depend on `Ω` only through the constants `(L, R)` of the bridge. The library theorems are stated
for Sobolev maps (`L^p` components with `L^p` weak partial derivatives, here the classical ones,
`G u i j = ∂ᵢ uⱼ`, the transpose of `jac u`).

The file ends with `#print axioms` for the six statements.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace Showcase.Proofs

open Rigidity Rigidity.CofDist Rigidity.TruncationSO
open Showcase (jac frob symm openCube)

variable {n : ℕ}

/-! ### Dictionary between the showcase definitions and the library -/

lemma jac_eq_toMat (u : E n → E n) (x : E n) : jac u x = toMat (fderiv ℝ u x) := rfl

lemma frob_eq_fnorm (M : Matrix (Fin n) (Fin n) ℝ) : frob M = fnorm (matL M) :=
  (fnorm_matL M).symm

lemma frob_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frob M := Real.sqrt_nonneg _

/-- The showcase `distSO` (infimum over `Matrix.specialOrthogonalGroup`) agrees with the library's
`Rigidity.distSO` (infimum over rotations `IsRotation`). -/
lemma distSO_eq (M : Matrix (Fin n) (Fin n) ℝ) : Showcase.distSO M = Rigidity.distSO (matL M) := by
  unfold Showcase.distSO Rigidity.distSO iInf
  congr 1
  ext t
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨⟨matL R, (isRotation_matL_iff _).2 R.2⟩, by simp [frob_eq_fnorm, matL_sub]⟩
  · rintro ⟨⟨R, hR⟩, rfl⟩
    exact ⟨⟨toMat R, (isRotation_iff_toMat_mem R).1 hR⟩, by simp [frob_eq_fnorm, matL_sub]⟩

lemma abs_le_frob (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |M i j| ≤ frob M := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc M i j ^ 2 ≤ ∑ j, M i j ^ 2 :=
        Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, M i j ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)

lemma measurable_jac_apply (u : E n → E n) (i j : Fin n) :
    Measurable fun x => jac u x i j :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ u (EuclideanSpace.single j 1))

lemma continuousOn_jac_apply {u : E n → E n} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (i j : Fin n) : ContinuousOn (fun x => jac u x i j) Ω :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)

lemma measurable_frob {f : E n → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j, Measurable fun x => f x i j) :
    Measurable fun x => frob (f x) :=
  (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hf i j).pow_const 2).sqrt

lemma norm_matVec_eq_frob (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖KornProof.matVec fun i j => M j i‖ = frob M := by
  rw [EuclideanSpace.norm_eq, frob, Fintype.sum_prod_type, Finset.sum_comm]
  simp [KornProof.matVec_apply]

/-- `SO(n)` is closed. -/
lemma isClosed_specialOrthogonalGroup :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ} := by
  have : {A : Matrix (Fin n) (Fin n) ℝ | A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ} =
      matL ⁻¹' {R | IsRotation R} := by
    ext A; simp [isRotation_matL_iff]
  rw [this]
  exact isCompact_setOf_isRotation.isClosed.preimage continuous_matL

/-! ### `L^p` norms and integrals of `p`-th powers -/

/-- `‖g‖_{L^p} = (∫ |g|^p)^{1/p}`. -/
lemma eLpNorm_ofReal_eq {V : Type*} [NormedAddCommGroup V] {g : E n → V} {μ : Measure (E n)}
    (hg : AEStronglyMeasurable g μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- From `‖F‖_p ≤ C ‖f‖_p` to `∫ |F|^p ≤ C^p ∫ |f|^p`. -/
lemma le_of_rpow_le {X Y : ℝ≥0∞} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (h : X ^ (1 / p) ≤ ENNReal.ofReal C * Y ^ (1 / p)) : X ≤ ENNReal.ofReal (C ^ p) * Y := by
  have := ENNReal.rpow_le_rpow h hp.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hC hp.le] at this

/-- A measurable real function with `∫ |h|^p < ∞` is in `L^p`. -/
lemma memLp_of_lintegral {h : E n → ℝ} {μ : Measure (E n)} (hm : Measurable h) {p : ℝ}
    (hp : 0 < p) (hI : ∫⁻ x, ENNReal.ofReal (|h x| ^ p) ∂μ < ⊤) :
    MemLp h (ENNReal.ofReal p) μ := by
  rw [memLp_iff]
  rw [eLpNorm_ofReal_eq hm.aestronglyMeasurable hp]
  simp only [Real.norm_eq_abs]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hI.ne

lemma memLp_entry {f : E n → Matrix (Fin n) (Fin n) ℝ} (hf : ∀ i j, Measurable fun x => f x i j)
    {S : Set (E n)} {p : ℝ} (hp : 0 < p)
    (hI : ∫⁻ x in S, ENNReal.ofReal (frob (f x) ^ p) < ⊤) (i j : Fin n) :
    MemLp (fun x => f x i j) (ENNReal.ofReal p) (volume.restrict S) := by
  have h : MemLp (fun x => frob (f x)) (ENNReal.ofReal p) (volume.restrict S) :=
    memLp_of_lintegral (measurable_frob hf) hp (by simpa [abs_of_nonneg (frob_nonneg _)] using hI)
  refine h.of_le (hf i j).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (frob_nonneg _)]
  exact abs_le_frob _ i j

/-- From `‖F‖_p ≤ C ‖f‖_p` (finite) to `∫ |F|^p ≤ C^p ∫ |f|^p`. (`F` is measurable since its
`L^p` norm is finite.) -/
lemma lintegral_le_of_eLpNorm_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {F : E n → V} {f : E n → W} {μ : Measure (E n)} (hf : AEStronglyMeasurable f μ) {C p : ℝ}
    (hC : 0 ≤ C) (hp : 0 < p) (hfin : eLpNorm f (ENNReal.ofReal p) μ < ⊤)
    (h : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ) :
    ∫⁻ x, ENNReal.ofReal (‖F x‖ ^ p) ∂μ ≤
      ENNReal.ofReal (C ^ p) * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ := by
  have hF : AEStronglyMeasurable F μ := aestronglyMeasurable_of_eLpNorm_ne_top
    (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne
  rw [eLpNorm_ofReal_eq hF hp, eLpNorm_ofReal_eq hf hp] at h
  exact le_of_rpow_le hC hp h

/-! ### Bounded Lipschitz domains are uniformly Lipschitz sets -/

/-- The orthogonal projection `y ↦ y - ⟪ν, y⟫ ν` onto `ν^⊥` is `1`-Lipschitz. -/
lemma lipschitzWith_proj {ν : E n} (hν : ‖ν‖ = 1) :
    LipschitzWith 1 fun y : E n => y - inner ℝ ν y • ν := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have e : (y - inner ℝ ν y • ν) - (z - inner ℝ ν z • ν) =
      (y - z) - inner ℝ ν (y - z) • ν := by
    rw [inner_sub_right, sub_smul]; abel
  rw [e]
  set w := y - z
  have h2 : ‖w - inner ℝ ν w • ν‖ ^ 2 = ‖w‖ ^ 2 - inner ℝ ν w ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hν, real_inner_comm, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h2]
  nlinarith [sq_nonneg (inner ℝ ν w)]

/-- The projection onto `ν^⊥` is invariant under translations along `ν`. -/
lemma proj_add_smul {ν : E n} (hν : ‖ν‖ = 1) (y : E n) (t : ℝ) :
    (y + t • ν) - inner ℝ ν (y + t • ν) • ν = y - inner ℝ ν y • ν := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν, add_smul]
  simp only [one_pow, mul_one]
  abel

/-- **The bridge.** A bounded Lipschitz domain (`Showcase.IsLipschitzDomain`, charts of
arbitrary size and Lipschitz constant at each boundary point) is an `(L, R)`-Lipschitz set
(`Sobolev.IsLipschitzSet`, charts of a fixed size `ε` and Lipschitz constant `L`) for some
constants `L` and `R`. -/
theorem exists_isLipschitzSet {Ω : Set (E n)} (h : Showcase.IsLipschitzDomain Ω) :
    ∃ (L : ℝ≥0) (R : ℝ), Sobolev.IsLipschitzSet L R Ω := by
  obtain ⟨hΩo, hΩb, hch⟩ := h
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hΩb
  -- the diameter condition holds for every scale `ε`, with `R = (|D| + 1) / ε`
  have key : ∀ (L : ℝ≥0) (ε : ℝ), 0 < ε → Sobolev.LipschitzCharts L ε Ω →
      Sobolev.IsLipschitzSet L ((|D| + 1) / ε) Ω := fun L ε hε hc =>
    ⟨hΩo, ε, hε, fun x hx y hy => by
      rw [div_mul_cancel₀ _ hε.ne']; linarith [hD hx hy, le_abs_self D], hc⟩
  rcases (frontier Ω).eq_empty_or_nonempty with hfr | hfr
  · exact ⟨0, _, key 0 1 one_pos fun x hx => by simp [hfr] at hx⟩
  choose! r hr ν hν g hg hball using hch
  choose! Lg hLg using hg
  have hcpt : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩb.closure.subset frontier_subset_closure)
  obtain ⟨t, htF, hcov⟩ := hcpt.elim_nhds_subcover (fun x => Metric.ball x (r x / 2))
    fun x hx => Metric.ball_mem_nhds x (half_pos (hr x hx))
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hfr
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact ⟨y, hy⟩
  set ε := t.inf' htne fun x => r x / 2
  have hε : 0 < ε := (Finset.lt_inf'_iff htne).2 fun x hx => half_pos (hr x (htF x hx))
  refine ⟨t.sup Lg, _, key _ ε hε fun x hx => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  have hyF := htF y hyt
  have hsub : Metric.ball x ε ⊆ Metric.ball y (r y) := by
    intro z hz
    rw [Metric.mem_ball] at hz hxy ⊢
    have : ε ≤ r y / 2 := Finset.inf'_le _ hyt
    calc dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
      _ < r y := by linarith
  refine ⟨ν y, fun z => g y (z - inner ℝ (ν y) z • ν y), hν y hyF, ?_, fun z s => ?_, ?_⟩
  · exact ((hLg y hyF).comp (lipschitzWith_proj (hν y hyF))).weaken
      (by simpa using Finset.le_sup (f := Lg) hyt)
  · simp only [proj_add_smul (hν y hyF)]
  · calc Metric.ball x ε ∩ Ω = Metric.ball x ε ∩ (Metric.ball y (r y) ∩ Ω) := by
          rw [← Set.inter_assoc, Set.inter_eq_left.2 hsub]
      _ = Metric.ball x ε ∩ (Metric.ball y (r y) ∩
            {z | inner ℝ (ν y) z < g y (z - inner ℝ (ν y) z • ν y)}) := by rw [hball y hyF]
      _ = _ := by rw [← Set.inter_assoc, Set.inter_eq_left.2 hsub]

/-! ### `C¹` maps on open sets: the library's weak partial derivatives -/

section Sobolev

variable {u : E n → E n} {U : Set (E n)}

/-- The library's weak partial derivatives `G i j = ∂ᵢ uⱼ`, here the classical ones. -/
noncomputable def G (u : E n → E n) (i j : Fin n) : E n → ℝ := BabyKorn.pd i (fun z => u z j)

lemma contDiffOn_comp (hu : ContDiffOn ℝ 1 u U) (j : Fin n) :
    ContDiffOn ℝ 1 (fun z => u z j) U :=
  (EuclideanSpace.proj j : E n →L[ℝ] ℝ).contDiff.comp_contDiffOn hu

lemma G_eq_of_isOpen (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {x : E n} (hx : x ∈ U)
    (i j : Fin n) : G u i j x = jac u x j i := by
  have hd : DifferentiableAt ℝ u x :=
    (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  simp [G, BabyKorn.pd, jac, fderiv_component_apply hd]

lemma jacL_G_of_isOpen (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {x : E n} (hx : x ∈ U) :
    jacL (G u) x = fderiv ℝ u x := by
  rw [← matL_toMat (fderiv ℝ u x), jacL]
  congr 1
  ext j i
  simp [G_eq_of_isOpen hU hu hx, jac]

lemma hasWeakPartialDeriv_G (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (i j : Fin n) :
    DeGiorgi.HasWeakPartialDeriv i (G u i j) (fun x => u x j) U :=
  BabyKorn.hasWeakPartialDeriv_of_contDiffOn hU (contDiffOn_comp hu j) i

/-- If `∫_U |Du|^p < ∞`, the weak partial derivatives are in `L^p(U)`. -/
lemma memLp_G (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {p : ℝ} (hp : 0 < p)
    (hI : ∫⁻ x in U, ENNReal.ofReal (frob (jac u x) ^ p) < ⊤) (i j : Fin n) :
    MemLp (G u i j) (ENNReal.ofReal p) (volume.restrict U) :=
  (memLp_entry (measurable_jac_apply u) hp hI j i).ae_eq
    (ae_restrict_of_forall_mem hU.measurableSet fun _ hx => (G_eq_of_isOpen hU hu hx i j).symm)

end Sobolev

/-! ### Korn's inequality -/

/-- **Korn's inequality** (Theorem 2.1 of the notes, `1 < p < ∞`), as stated in the showcase. -/
theorem korn : Showcase.KornStatement := by
  intro n p hp Ω hΩ hconn
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, one_pos, fun u _ _ => ⟨0, by simp, by simp [frob, Real.zero_rpow hp0.ne']⟩⟩
  have : NeZero n := ⟨hn⟩
  have hΩo : IsOpen Ω := hΩ.1
  obtain ⟨L, R, hLR⟩ := exists_isLipschitzSet hΩ
  obtain ⟨C₀, -, h⟩ := KornProof.korn_eLpNorm (d := n) L R hp
  set C := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C ^ p, by positivity, fun u hu hI => ?_⟩
  have hG := memLp_G hΩo hu hp0 hI
  obtain ⟨A, hskew, hA⟩ := h Ω hLR hconn.isPreconnected u (G u)
    (fun j => (contDiffOn_comp hu j).continuousOn.locallyIntegrableOn hΩo.measurableSet)
    (hasWeakPartialDeriv_G hΩo hu) hG
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hS := KornProof.memLp_matVec hP1 (KornProof.memLp_sym hG)
  have hle := lintegral_le_of_eLpNorm_le hS.aestronglyMeasurable hC.le hp0 hS.eLpNorm_lt_top
    (hA.trans (by gcongr; exact le_max_left _ _))
  refine ⟨Matrix.of fun i j => A j i, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    rw [hskew i j, neg_neg]
  calc ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x - Matrix.of fun i j => A j i) ^ p)
      = ∫⁻ x in Ω, ENNReal.ofReal (‖KornProof.matVec fun i j => G u i j x - A i j‖ ^ p) :=
        setLIntegral_congr_fun hΩo.measurableSet fun x hx => by
          rw [← norm_matVec_eq_frob]
          congr 4
          ext i j
          simp [G_eq_of_isOpen hΩo hu hx]
    _ ≤ ENNReal.ofReal (C ^ p) * ∫⁻ x in Ω,
          ENNReal.ofReal (‖KornProof.matVec fun i j => (G u i j x + G u j i x) / 2‖ ^ p) := hle
    _ = _ := by
        congr 1
        refine setLIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
        rw [← norm_matVec_eq_frob]
        congr 4
        ext i j
        simp only [symm, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
          G_eq_of_isOpen hΩo hu hx]
        ring

/-! ### Geometric rigidity -/

/-- `|M|^p ≤ 2^{p-1} (dist^p(M, SO(n)) + n^{p/2})`, as `|M| ≤ dist(M, SO(n)) + √n`. -/
lemma ofReal_frob_rpow_le (M : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (frob M ^ p) ≤
      2 ^ (p - 1) * (ENNReal.ofReal (Showcase.distSO M ^ p) + ENNReal.ofReal (√n ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hd := Rigidity.distSO_nonneg (matL M)
  rw [← ENNReal.ofReal_rpow_of_nonneg (frob_nonneg _) hp0, distSO_eq,
    ← ENNReal.ofReal_rpow_of_nonneg hd hp0,
    ← ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0]
  calc ENNReal.ofReal (frob M) ^ p
      ≤ (ENNReal.ofReal (Rigidity.distSO (matL M)) + ENNReal.ofReal √n) ^ p := by
        rw [← ENNReal.ofReal_add hd (Real.sqrt_nonneg _)]
        gcongr
        rw [frob_eq_fnorm]
        exact fnorm_le_distSO_add _
    _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp

/-- **Geometric rigidity** (Theorem 3.1 of the notes, `1 < p < ∞`), as stated in the showcase. -/
theorem fjm : Showcase.FJMStatement := by
  intro n p hp Ω hΩ hconn
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, one_pos, fun u _ => ⟨1, one_mem _, by simp [frob, Real.zero_rpow hp0.ne']⟩⟩
  have : NeZero n := ⟨hn⟩
  have hΩo : IsOpen Ω := hΩ.1
  obtain ⟨L, R, hLR⟩ := exists_isLipschitzSet hΩ
  obtain ⟨C, hC, h⟩ := FJMAffine.fjm_rotation_lintegral_Lp (n := n) L R hp
  have hCle : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hC]
    exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
  refine ⟨C.toReal + 1, by positivity, fun u hu => ?_⟩
  set I := ∫⁻ x in Ω, ENNReal.ofReal (Showcase.distSO (jac u x) ^ p)
  by_cases hItop : I = ⊤
  · refine ⟨1, one_mem _, ?_⟩
    rw [hItop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  -- `Du ∈ L^p(Ω)`
  have hI : ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x) ^ p) < ⊤ := by
    have hvol : volume Ω < ⊤ := hΩ.2.1.measure_lt_top
    calc ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x) ^ p)
        ≤ ∫⁻ x in Ω, 2 ^ (p - 1) * (ENNReal.ofReal (Showcase.distSO (jac u x) ^ p) +
            ENNReal.ofReal (√n ^ p)) := lintegral_mono fun x => ofReal_frob_rpow_le _ hp.le
      _ = 2 ^ (p - 1) * (I + ENNReal.ofReal (√n ^ p) * volume Ω) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const,
            setLIntegral_const]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
            (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hItop,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol⟩)
  -- `u - a ∈ L^p(Ω)` for a constant vector `a` (Poincaré)
  obtain ⟨a, ha⟩ := Sobolev.poincare_lipschitzSet_vector hLR hconn.isPreconnected hp.le hu
  set v : E n → E n := fun x => u x - a
  have hjac : ∀ x, jac v x = jac u x := fun x => by
    change toMat (fderiv ℝ (fun y => u y - a) x) = toMat (fderiv ℝ u x)
    rw [fderiv_sub_const]
  have hv : ContDiffOn ℝ 1 v Ω := hu.sub contDiffOn_const
  have hvI : ∫⁻ x in Ω, ENNReal.ofReal (frob (jac v x) ^ p) < ⊤ := by simpa only [hjac] using hI
  have hvL : MemLp v (ENNReal.ofReal p) (volume.restrict Ω) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
      ENNReal.ofReal_ne_top (hv.continuousOn.aestronglyMeasurable hΩo.measurableSet),
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_top_of_le_ne_top ?_ ha)
    have hK := Sobolev.weightedPoincareConst_ne_top (d := n) (L := max (L : ℝ) 1) (R := R) hp.le
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp [hp0.le]) ?_)
      (by simp [hp0.le])) ?_
    · simpa using hK
    refine ne_top_of_le_ne_top hI.ne (setLIntegral_mono' hΩo.measurableSet fun x hx => ?_)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
    rw [frob_eq_fnorm, jac_eq_toMat, matL_toMat]
    exact opNorm_le_fnorm _
  obtain ⟨Q, hQ, hb⟩ := h Ω hLR hconn.isPreconnected v (G v)
    (fun j => (EuclideanSpace.proj j : E n →L[ℝ] ℝ).comp_memLp' hvL)
    (memLp_G hΩo hv hp0 hvI) (hasWeakPartialDeriv_G hΩo hv)
  refine ⟨toMat Q, (isRotation_iff_toMat_mem Q).1 hQ, ?_⟩
  calc ∫⁻ x in Ω, ENNReal.ofReal (frob (jac u x - toMat Q) ^ p)
      = ∫⁻ x in Ω, ENNReal.ofReal (fnorm (jacL (G v) x - Q) ^ p) :=
        setLIntegral_congr_fun hΩo.measurableSet fun x hx => by
          rw [frob_eq_fnorm, matL_sub, ← hjac, jac_eq_toMat, matL_toMat, matL_toMat,
            jacL_G_of_isOpen hΩo hv hx]
    _ ≤ C * ∫⁻ x in Ω, ENNReal.ofReal (Rigidity.distSO (jacL (G v) x)) ^ p := hb
    _ = C * I := by
        congr 1
        refine setLIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (Rigidity.distSO_nonneg _) hp0.le, distSO_eq,
          ← hjac, jac_eq_toMat, matL_toMat, jacL_G_of_isOpen hΩo hv hx]
    _ ≤ _ := by gcongr

/-! ### The Calderón–Zygmund estimate -/

section CZ

open CZ HarmonicSplit
open scoped InnerProductSpace

variable [NeZero n]

omit [NeZero n] in
lemma hasCompactSupport_finsetSum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ}
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) : HasCompactSupport fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The Laplacian `Δφ = ∑ₖ ∂ₖ∂ₖφ`. -/
noncomputable def lap (φ : E n → ℝ) (x : E n) : ℝ := ∑ k, Showcase.secondPartial φ k k x

omit [NeZero n] in
lemma secondPartial_eq (φ : E n → ℝ) (i j : Fin n) :
    Showcase.secondPartial φ i j = BabyKorn.pd i (BabyKorn.pd j φ) := rfl

lemma contDiff_pd {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ContDiff ℝ ∞ (BabyKorn.pd i φ) :=
  BabyKorn.pd_contDiff hφ i

omit [NeZero n] in
lemma hasCompactSupport_pd {φ : E n → ℝ} (hc : HasCompactSupport φ) (i : Fin n) :
    HasCompactSupport (BabyKorn.pd i φ) :=
  hc.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))

lemma contDiff_lap {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lap φ) := by
  change ContDiff ℝ ∞ fun x => ∑ k, BabyKorn.pd k (BabyKorn.pd k φ) x
  exact ContDiff.sum fun k _ => contDiff_pd (contDiff_pd hφ k) k

omit [NeZero n] in
lemma hasCompactSupport_lap {φ : E n → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (lap φ) := by
  change HasCompactSupport fun x => ∑ k, BabyKorn.pd k (BabyKorn.pd k φ) x
  exact hasCompactSupport_finsetSum _ fun k _ => hasCompactSupport_pd (hasCompactSupport_pd hc k) k

/-- The field `(Δφ) eⱼ`. -/
noncomputable def lapField (φ : E n → ℝ) (j : Fin n) : Fin n → E n → ℝ :=
  fun k x => if k = j then lap φ x else 0

lemma isL2_lapField {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin n) :
    IsL2 (lapField φ j) := fun k => by
  unfold lapField
  split_ifs
  · exact (contDiff_lap hφ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_lap hc)
  · exact MemLp.zero

lemma integrable_pd_mul {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (i j : Fin n) :
    Integrable fun x => BabyKorn.pd i f x * BabyKorn.pd j g x :=
  ((contDiff_pd hf i).continuous.mul (contDiff_pd hg j).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_pd hgc j).mul_left

/-- **The Helmholtz projection of `(Δφ) eⱼ` is `∇∂ⱼφ`.** -/
lemma helmV_lap {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin n) :
    helmV (lapField φ j) (isL2_lapField hφ hc j) =
      grad (isTest_univ (contDiff_pd hφ j) (hasCompactSupport_pd hc j)) := by
  set ψ := BabyKorn.pd j φ
  have hψ := isTest_univ (contDiff_pd hφ j) (hasCompactSupport_pd hc j)
  have hf := isL2_lapField hφ hc j
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (grad_mem_KR hψ) fun w hw => ?_
  set a := toV (lapField φ j) (isL2_restrict hf) - grad hψ
  -- `a ⟂ ∇η` for all test functions `η`, hence `a ⟂ KR n`
  have hH0 : H0 (univ : Set (E n)) ≤ (ℝ ∙ a)ᗮ := by
    rintro w ⟨η, hη, hw⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero,
      inner_VR, inner_VR]
    have hw' : ∀ k, (w.ofLp k : E n → ℝ) =ᵐ[volume] pdf η k := fun k => ae_univ (hw k)
    have e1 : ∫ x, ∑ k, ((toV (lapField φ j) (isL2_restrict hf)).ofLp k : E n → ℝ) x *
        (w.ofLp k : E n → ℝ) x = ∫ x, lap φ x * BabyKorn.pd j η x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (toV_ae' _ hf), ae_all_iff.2 hw'] with x h1 h2
      simp only [h1, h2, lapField, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rfl
    have e2 : ∫ x, ∑ k, ((grad hψ).ofLp k : E n → ℝ) x * (w.ofLp k : E n → ℝ) x =
        ∫ x, ∑ k, BabyKorn.pd k ψ x * BabyKorn.pd k η x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (grad_ae' hψ), ae_all_iff.2 hw'] with x h1 h2
      simp only [h1, h2]
      rfl
    rw [e1, e2,
      integral_finsetSum _ fun k _ => integrable_pd_mul (contDiff_pd hφ j) hη.1 hη.2.1 k k]
    have hlap : (fun x => lap φ x * BabyKorn.pd j η x) =
        fun x => ∑ k, BabyKorn.pd k (BabyKorn.pd k φ) x * BabyKorn.pd j η x := by
      funext x
      simp only [lap, Finset.sum_mul]
      rfl
    rw [hlap, integral_finsetSum _ fun k _ => integrable_pd_mul (contDiff_pd hφ k) hη.1 hη.2.1 k j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [BabyKorn.swap_smooth (contDiff_pd hφ k) hη.1 hη.2.1 k j]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change BabyKorn.pd j (BabyKorn.pd k φ) x * BabyKorn.pd k η x =
      BabyKorn.pd k (BabyKorn.pd j φ) x * BabyKorn.pd k η x
    congr 1
    exact pd_pd_comm hφ k j x
  have hcl : KR n ≤ (ℝ ∙ a)ᗮ :=
    Submodule.topologicalClosure_minimal _ hH0 (Submodule.isClosed_orthogonal _)
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hcl hw))

omit [NeZero n] in
/-- `nrm1 ((Δφ) eⱼ) = |Δφ|`. -/
lemma nrm1_lapField (φ : E n → ℝ) (j : Fin n) : nrm1 (lapField φ j) = fun x => |lap φ x| := by
  funext x
  simp [nrm1, lapField, apply_ite]

theorem calderon_zygmund_pos {p : ℝ} (hp : 1 < p) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i j : Fin n) :
    ∫⁻ x, ENNReal.ofReal (|Showcase.secondPartial φ i j x| ^ p) ≤
      ENNReal.ofReal (czConst n p ^ p) *
        ∫⁻ x, ENNReal.ofReal (|∑ k, Showcase.secondPartial φ k k x| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hf := isL2_lapField hφ hc j
  have hψ := isTest_univ (contDiff_pd hφ j) (hasCompactSupport_pd hc j)
  obtain ⟨-, -, hbound⟩ := helm_Lp (n := n) hp hf
  -- `helm f = ∇∂ⱼφ` a.e.
  have hae : ∀ k, helm (lapField φ j) k =ᵐ[volume] pdf (BabyKorn.pd j φ) k := fun k => by
    rw [helm_eq hf, helmV_lap hφ hc j]
    exact grad_ae' hψ k
  have hn1 : nrm1 (helm (lapField φ j)) =ᵐ[volume] nrm1 fun k => pdf (BabyKorn.pd j φ) k := by
    filter_upwards [ae_all_iff.2 hae] with x hx
    simp only [nrm1, hx]
  have hCZ : 0 ≤ czConst n p := czConst_nonneg hp
  have hlapL : MemLp (lap φ) (ENNReal.ofReal p) volume :=
    (contDiff_lap hφ).continuous.memLp_of_hasCompactSupport (hasCompactSupport_lap hc)
  have hle : eLpNorm (fun x => Showcase.secondPartial φ i j x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (czConst n p) * eLpNorm (lap φ) (ENNReal.ofReal p) volume := by
    calc eLpNorm (fun x => Showcase.secondPartial φ i j x) (ENNReal.ofReal p) volume
        ≤ eLpNorm (nrm1 fun k => pdf (BabyKorn.pd j φ) k) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_real
            (contDiff_pd (contDiff_pd hφ j) i).continuous.aestronglyMeasurable fun x => ?_
          rw [Real.norm_eq_abs, nrm1]
          exact Finset.single_le_sum (f := fun k => |pdf (BabyKorn.pd j φ) k x|)
            (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      _ = eLpNorm (nrm1 (helm (lapField φ j))) (ENNReal.ofReal p) volume :=
          (eLpNorm_congr_ae hn1).symm
      _ ≤ _ := hbound
      _ = ENNReal.ofReal (czConst n p) * eLpNorm (lap φ) (ENNReal.ofReal p) volume := by
          rw [nrm1_lapField]
          simp_rw [← Real.norm_eq_abs]
          rw [eLpNorm_norm _ hlapL.aestronglyMeasurable]
  have := lintegral_le_of_eLpNorm_le hlapL.aestronglyMeasurable hCZ hp0 hlapL.eLpNorm_lt_top hle
  simpa only [Real.norm_eq_abs, lap] using this

end CZ

/-- **The Calderón–Zygmund estimate** (Theorem 2.6 of the notes), as stated in the showcase. -/
theorem calderon_zygmund : Showcase.CalderonZygmundStatement := by
  intro n p hp
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, one_pos, fun φ _ _ i => i.elim0⟩
  have : NeZero n := ⟨hn⟩
  have h0 : 0 ≤ CZ.czConst n p ^ p := Real.rpow_nonneg (CZ.czConst_nonneg hp) p
  refine ⟨CZ.czConst n p ^ p + 1, by positivity, fun φ hφ hc i j =>
    (calderon_zygmund_pos hp hφ hc i j).trans ?_⟩
  gcongr
  linarith

/-! ### The weighted Poincaré inequality -/

/-- **The weighted Poincaré inequality** (Theorem 2.9 of the notes), as stated in the
showcase. -/
theorem weighted_poincare : Showcase.WeightedPoincareStatement := by
  intro n p hp Ω hΩ hconn
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, one_pos, fun u _ => ⟨u 0, ?_⟩⟩
    calc ∫⁻ x in Ω, ENNReal.ofReal (|u x - u 0| ^ p) = ∫⁻ _ in Ω, 0 :=
          lintegral_congr fun x => by
            rw [Subsingleton.elim x 0, sub_self, abs_zero, Real.zero_rpow hp0.ne',
              ENNReal.ofReal_zero]
      _ ≤ _ := by rw [lintegral_zero]; exact bot_le
  have : NeZero n := ⟨hn⟩
  obtain ⟨L, R, hLR⟩ := exists_isLipschitzSet hΩ
  obtain ⟨K, hK, hKtop⟩ : ∃ K : ℝ≥0∞, K = Sobolev.weightedPoincareConst n p (max (L : ℝ) 1) R ∧
      K ≠ ⊤ := ⟨_, rfl, Sobolev.weightedPoincareConst_ne_top hp⟩
  have hKle : K ≤ ENNReal.ofReal (K.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hKtop]
    exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
  refine ⟨K.toReal + 1, by positivity, fun u hu => ?_⟩
  obtain ⟨b, hb⟩ := Sobolev.weighted_poincare hLR hconn.isPreconnected hp hu
  refine ⟨b, ?_⟩
  calc ∫⁻ x in Ω, ENNReal.ofReal (|u x - b| ^ p) = ∫⁻ x in Ω, ‖u x - b‖ₑ ^ p :=
        lintegral_congr fun x => by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    _ ≤ K * ∫⁻ x in Ω, ENNReal.ofReal (Metric.infDist x (frontier Ω)) ^ p *
          ‖fderiv ℝ u x‖ₑ ^ p := by rw [hK]; exact hb
    _ = K * ∫⁻ x in Ω,
          ENNReal.ofReal ((Metric.infDist x (frontier Ω) * ‖fderiv ℝ u x‖) ^ p) := by
        congr 1
        refine lintegral_congr fun x => ?_
        have h0 := Metric.infDist_nonneg (x := x) (s := frontier Ω)
        rw [Real.mul_rpow h0 (norm_nonneg _), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg h0 hp0.le,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    _ ≤ _ := by gcongr

/-! ### Korn's inequality and geometric rigidity fail for `p = 1` and `p = ∞` -/

lemma openCube_zero_one : openCube (0 : E n) 1 = Laminate.box 0 1 := by
  ext y
  simp [openCube, Laminate.box]

lemma isOpen_openCube : IsOpen (openCube (0 : E n) 1) := by
  rw [openCube_zero_one]; exact Laminate.isOpen_box _ _

lemma continuous_frob {f : E n → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j, Continuous fun x => f x i j) : Continuous fun x => frob (f x) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hf i j).pow 2).sqrt

lemma continuous_jac_apply {u : E n → E n} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    Continuous fun x => jac u x i j :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma continuous_frob_jac_sub {u : E n → E n} (hu : ContDiff ℝ ∞ u)
    (A : Matrix (Fin n) (Fin n) ℝ) : Continuous fun x => frob (jac u x - A) :=
  continuous_frob (f := fun x => jac u x - A) fun i j =>
    (continuous_jac_apply hu i j).sub continuous_const

lemma distSO_jac (v : E n → E n) (x : E n) :
    Showcase.distSO (jac v x) = Rigidity.distSO (fderiv ℝ v x) := by
  rw [distSO_eq, jac_eq_toMat, matL_toMat]

lemma continuous_distSO_jac {v : E n → E n} (hv : ContDiff ℝ ∞ v) :
    Continuous fun x => Showcase.distSO (jac v x) := by
  simp_rw [distSO_jac]
  exact continuous_distSO.comp (hv.continuous_fderiv (by simp))

lemma measurable_symm_jac (u : E n → E n) (i j : Fin n) :
    Measurable fun x => symm (jac u x) i j := by
  simp only [symm, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  exact ((measurable_jac_apply u i j).add (measurable_jac_apply u j i)).const_mul _

/-- `‖g‖_{L^1} = ∫ g` for `g ≥ 0`. -/
lemma eLpNorm_one_eq {g : E n → ℝ} {μ : Measure (E n)} (hg : AEStronglyMeasurable g μ)
    (h0 : ∀ x, 0 ≤ g x) : eLpNorm g 1 μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hg]
  exact lintegral_congr fun x => Real.eNorm_eq_ofReal (h0 x)

/-- A pointwise bound `|g| ≤ c` bounds the essential supremum. -/
lemma eLpNorm_top_le {g : E n → ℝ} {μ : Measure (E n)} (hg : AEStronglyMeasurable g μ) {c : ℝ}
    (h : ∀ x, |g x| ≤ c) : eLpNorm g ⊤ μ ≤ ENNReal.ofReal c := by
  rw [eLpNorm_exponent_top hg]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact h x)

/-- If the continuous function `g` exceeds `c ≥ 0` at a point of the open set `S`, then it
exceeds `c` on a set of positive measure, so its essential supremum on `S` is larger than `c`. -/
lemma ofReal_lt_eLpNorm_top {g : E n → ℝ} (hg : Continuous g) {S : Set (E n)} (hS : IsOpen S)
    {x : E n} (hx : x ∈ S) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < g x) :
    ENNReal.ofReal c < eLpNorm g ⊤ (volume.restrict S) := by
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  by_contra! h
  have hU : IsOpen (S ∩ g ⁻¹' Ioi c) := hS.inter (isOpen_Ioi.preimage hg)
  have hpos : 0 < volume (S ∩ g ⁻¹' Ioi c) := hU.measure_pos volume ⟨x, hx, hc⟩
  have hae : ∀ᵐ y ∂(volume.restrict S), ‖g y‖ₑ ≤ ENNReal.ofReal c :=
    (eNorm_ae_le_eLpNormEssSup g _).mono fun y hy => hy.trans h
  rw [ae_restrict_iff' hS.measurableSet] at hae
  refine hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hae] with y hy ⟨hyS, hyc⟩
  have h1 := hy hyS
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hc0] at h1
  exact absurd (lt_of_lt_of_le (show c < g y from hyc) (le_abs_self _)) (not_lt.2 h1)

/-- **Korn's inequality fails for `p = 1`** (Section 4 of the notes), as stated in the
showcase. -/
theorem korn_L1_counterexample : Showcase.KornL1CounterexampleStatement := by
  intro n hn C
  obtain ⟨u, hu, h⟩ := Laminate.exists_smooth_korn_L1_counterexample hn C
  refine ⟨u, hu, fun A => ?_⟩
  rw [openCube_zero_one]
  exact h A

/-- **Geometric rigidity fails for `p = 1`**, as stated in the showcase. -/
theorem fjm_L1_counterexample : Showcase.FJML1CounterexampleStatement := by
  intro n hn C
  obtain ⟨v, hv, h⟩ := Laminate.exists_smooth_fjm_L1_counterexample hn C
  refine ⟨v, hv, fun A => ?_⟩
  rw [openCube_zero_one]
  simp_rw [distSO_jac]
  exact h A

/-- **Korn's inequality fails for `p = 1` and for `p = ∞`** (Section 4 of the notes), with
Mathlib's `L^p` norm `eLpNorm` on the unit cube. Restated in `MainResults.lean`. -/
theorem korn_counterexample_Lp (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : p = 1 ∨ p = ⊤) (C : ℝ) :
    ∃ u : E n → E n, ContDiff ℝ ∞ u ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C *
          eLpNorm (fun x => frob (symm (jac u x))) p (volume.restrict (openCube 0 1)) <
        eLpNorm (fun x => frob (jac u x - A)) p (volume.restrict (openCube 0 1)) := by
  have hmS : ∀ u : E n → E n, AEStronglyMeasurable (fun x => frob (symm (jac u x)))
      (volume.restrict (openCube 0 1)) := fun u =>
    (measurable_frob (measurable_symm_jac u)).aestronglyMeasurable
  rcases hp with rfl | rfl
  · obtain ⟨u, hu, h⟩ := korn_L1_counterexample n hn C
    refine ⟨u, hu, fun A => ?_⟩
    rw [eLpNorm_one_eq (hmS u) fun _ => frob_nonneg _,
      eLpNorm_one_eq (continuous_frob_jac_sub hu A).aestronglyMeasurable fun _ => frob_nonneg _]
    exact h A
  · obtain ⟨u, hu, hs, h⟩ := Linfty.exists_smooth_korn_Linfty_counterexample hn (max C 0)
    refine ⟨u, hu, fun A => ?_⟩
    obtain ⟨x, hx, hxA⟩ := h A
    have hx' : x ∈ openCube (0 : E n) 1 := by rw [openCube_zero_one]; exact hx
    calc ENNReal.ofReal C *
          eLpNorm (fun x => frob (symm (jac u x))) ⊤ (volume.restrict (openCube 0 1))
        ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal 1 := by
          gcongr
          · exact le_max_left _ _
          · exact eLpNorm_top_le (hmS u) fun y => by rw [abs_of_nonneg (frob_nonneg _)]; exact hs y
      _ = ENNReal.ofReal (max C 0) := by rw [ENNReal.ofReal_one, mul_one]
      _ < _ := ofReal_lt_eLpNorm_top (continuous_frob_jac_sub hu A) isOpen_openCube hx'
          (le_max_right _ _) hxA

/-- **Geometric rigidity fails for `p = 1` and for `p = ∞`** (Section 4 of the notes), with
Mathlib's `L^p` norm `eLpNorm` on the unit cube. Restated in `MainResults.lean`. -/
theorem fjm_counterexample_Lp (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : p = 1 ∨ p = ⊤) (C : ℝ) :
    ∃ v : E n → E n, ContDiff ℝ ∞ v ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C *
          eLpNorm (fun x => Showcase.distSO (jac v x)) p (volume.restrict (openCube 0 1)) <
        eLpNorm (fun x => frob (jac v x - A)) p (volume.restrict (openCube 0 1)) := by
  rcases hp with rfl | rfl
  · obtain ⟨v, hv, h⟩ := fjm_L1_counterexample n hn C
    refine ⟨v, hv, fun A => ?_⟩
    rw [eLpNorm_one_eq (continuous_distSO_jac hv).aestronglyMeasurable
        fun _ => by rw [distSO_jac]; exact Rigidity.distSO_nonneg _,
      eLpNorm_one_eq (continuous_frob_jac_sub hv A).aestronglyMeasurable fun _ => frob_nonneg _]
    exact h A
  · set C' := max C 0
    have hC' : 0 ≤ C' := le_max_right _ _
    have hε : 0 < 1 / (C' + 1) := by positivity
    obtain ⟨v, hv, hd, h⟩ := Linfty.exists_smooth_fjm_Linfty_counterexample hn hε
    refine ⟨v, hv, fun A => ?_⟩
    obtain ⟨x, hx, hxA⟩ := h A
    have hx' : x ∈ openCube (0 : E n) 1 := by rw [openCube_zero_one]; exact hx
    have hlt : C' * (1 / (C' + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    calc ENNReal.ofReal C *
          eLpNorm (fun x => Showcase.distSO (jac v x)) ⊤ (volume.restrict (openCube 0 1))
        ≤ ENNReal.ofReal C' * ENNReal.ofReal (1 / (C' + 1)) := by
          gcongr
          · exact le_max_left _ _
          · refine eLpNorm_top_le (continuous_distSO_jac hv).aestronglyMeasurable fun y => ?_
            rw [distSO_jac, abs_of_nonneg (Rigidity.distSO_nonneg _)]
            exact hd y
      _ = ENNReal.ofReal (C' * (1 / (C' + 1))) := (ENNReal.ofReal_mul hC').symm
      _ < _ := ofReal_lt_eLpNorm_top (continuous_frob_jac_sub hv A) isOpen_openCube hx'
          (by positivity) (hlt.trans_le hxA)

end Showcase.Proofs

/-! ### Axioms -/

#print axioms Showcase.Proofs.korn
#print axioms Showcase.Proofs.fjm
#print axioms Showcase.Proofs.weighted_poincare
#print axioms Showcase.Proofs.calderon_zygmund
#print axioms Showcase.Proofs.korn_L1_counterexample
#print axioms Showcase.Proofs.fjm_L1_counterexample
