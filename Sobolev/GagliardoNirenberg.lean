/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.SecondOrder

/-!
# The Gagliardo–Nirenberg inequality (first order)

Let `E` be a real normed space of finite dimension `n ≥ 2` with an additive Haar measure `μ`
(e.g. `ℝⁿ = EuclideanSpace ℝ (Fin n)` with `volume`), and let `p, q, r, θ` be real numbers with
`1 ≤ p`, `0 < r`, `0 < q`, `0 ≤ θ ≤ 1` and the scaling relation
`q⁻¹ = θ (p⁻¹ - n⁻¹) + (1 - θ) r⁻¹`.
Then there is a constant `C` (depending on `E, μ, p, q, r, θ`, not on `g`) with
`‖g‖_{L^q} ≤ C ‖g‖_{L^r}^{1-θ} ‖Dg‖_{L^p}^θ` for every `C¹` function `g` with compact support.
Norms are `eLpNorm` (in `ℝ≥0∞`, exponents `ENNReal.ofReal _`), `Dg = fderiv ℝ g`.

## Main results

* `eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`: Hölder interpolation (log-convexity of `Lᵖ` norms):
  `q⁻¹ = (1 - t) r⁻¹ + t s⁻¹`, `t ∈ [0,1]` imply `‖f‖_q ≤ ‖f‖_r^{1-t} ‖f‖_s^t` (any measure,
  `r, s > 0`).
* `exists_eLpNorm_le_gagliardoNirenberg_inner`: values in a real inner product space (of any
  dimension); `exists_eLpNorm_le_gagliardoNirenberg`: values in a finite-dimensional normed space.
* `eLpNorm_le_gagliardoNirenberg_of_memLp_of_hasCompactSupport`: such a bound for `C¹` functions
  with compact support extends, with the same constant, to `C¹` functions in `Lᵖ ∩ Lʳ` (any
  measure); `exists_eLpNorm_le_gagliardoNirenberg_of_memLp`.
* `exists_eLpNorm_le_gagliardoNirenberg_euclidean`: real functions on `ℝᵈ`, relation stated with
  `d`.
* `exists_eLpNorm_le_gagliardoNirenberg_of_hasWeakGrad` (and `..._of_memW1pWitness`): Sobolev
  functions `u ∈ Lᵖ ∩ Lʳ(ℝᵈ)`, `1 ≤ r`, with weak gradient `G ∈ Lᵖ`:
  `‖u‖_q ≤ C ‖u‖_r^{1-θ} ‖G‖_p^θ`. The extra hypothesis `u ∈ Lᵖ` is used to cut off at infinity.
* `exists_eLpNorm_four_pow_le_ladyzhenskaya`: Ladyzhenskaya's inequality
  `‖g‖_{L⁴(ℝ²)}⁴ ≤ C ‖g‖_{L²}² ‖Dg‖_{L²}²`.

## Range of parameters

For `θ ∈ [0, 1]` the hypotheses are exactly the admissible ones with finite `q`.
If `p < n`, then `q⁻¹` is a convex combination of `p⁻¹ - n⁻¹ > 0` and `r⁻¹ > 0`, so `q` is
determined, finite and positive for every `θ ∈ [0, 1]`, `r > 0`; `θ = 1` is Sobolev's inequality.
If `p ≥ n`, then `p⁻¹ - n⁻¹ ≤ 0`, and `0 < q` amounts to `θ (n⁻¹ - p⁻¹) < (1 - θ) r⁻¹`; this
forces `θ < 1` and `q ≥ r` (the case `p > n`, `q = ∞` is not covered). The hypothesis `1 ≤ q` is
not needed (it is automatic if `r ≥ 1`), and `0 < r < 1` is allowed for `C¹` functions. The
dimension must satisfy `n ≥ 2`.

## Proof

1. Interpolation: Hölder applied to `‖f‖ = ‖f‖^{1-t} ‖f‖^t`.
2. Endpoint: an exponent `s ≥ q` at which the inequality holds with power `θs ≥ θ`, where `s`
   and `θs` satisfy the scaling relation.
   * `p < n`: `s = p*`, `θs = 1`, Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq_inner`.
   * `p ≥ n`: power trick. With `γ = 1 + r + q`, `n' = n/(n-1)`, `p' = p/(p-1)`, the `L¹` Sobolev
     inequality `eLpNorm_le_eLpNorm_fderiv_one` for the `C¹` function `‖g‖^γ` and Hölder give
     `‖g‖_s^γ ≤ C γ ‖g‖_t^{γ-1} ‖Dg‖_p`, `s = γ n'`, `t = (γ - 1) p'`. Since `p ≥ n`,
     `r ≤ t ≤ s`; interpolating `‖g‖_t` between `‖g‖_r` and `‖g‖_s` and absorbing
     (`‖g‖_s < ∞`) gives `‖g‖_s ≤ K ‖g‖_r^{1-θs} ‖Dg‖_p^{θs}`; the scaling relation for `s` is
     checked algebraically, and `q ≤ s` gives `θ ≤ θs`.
3. Interpolation between `r` and `s` with `t = θ/θs`; the powers combine to `1 - θ` and `θ`.
4. Finite-dimensional targets: transport along `toEuclidean`. Functions in `Lᵖ ∩ Lʳ`: cut off
   with `χ(x/R)`, `R → ∞`, Fatou. Sobolev functions: mollify, `ρₖ ⋆ u` is smooth, in `Lᵖ ∩ Lʳ`
   with `‖ρₖ ⋆ u‖_r ≤ ‖u‖_r` and `∂ᵢ(ρₖ ⋆ u) → Gᵢ` in `Lᵖ`; Fatou along an a.e. convergent
   subsequence.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convolution

namespace Sobolev

section Interpolation

variable {α F : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]

/-- **Hölder interpolation** (log-convexity of `Lᵖ` norms): if `q⁻¹ = (1 - t) r⁻¹ + t s⁻¹` with
`r, s > 0` and `t ∈ [0, 1]`, then `‖f‖_q ≤ ‖f‖_r^{1-t} ‖f‖_s^t`. -/
theorem eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow {f : α → F} (hf : AEStronglyMeasurable f μ)
    {q r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hq : q⁻¹ = (1 - t) * r⁻¹ + t * s⁻¹) :
    eLpNorm f (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal r) μ ^ (1 - t) * eLpNorm f (ENNReal.ofReal s) μ ^ t := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · have : q = r := by simpa using hq
    simp [this]
  rcases ht₁.eq_or_lt with rfl | ht₁
  · have : q = s := by simpa using hq
    simp [this]
  have h1t : 0 < 1 - t := by linarith
  have hq0 : 0 < q := inv_pos.mp (by rw [hq]; positivity)
  have ha : 0 < r / (1 - t) := div_pos hr h1t
  have hb : 0 < s / t := div_pos hs ht₀
  have : ENNReal.HolderTriple (ENNReal.ofReal (r / (1 - t))) (ENNReal.ofReal (s / t))
      (ENNReal.ofReal q) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_inv_of_pos hq0, hq]
    congr 1
    field_simp
  have hf1 : AEStronglyMeasurable (fun x => ‖f x‖ ^ (1 - t)) μ :=
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hf2 : AEStronglyMeasurable (fun x => ‖f x‖ ^ t) μ :=
    (hf.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have key : eLpNorm f (ENNReal.ofReal q) μ =
      eLpNorm (fun x => ‖f x‖ ^ (1 - t) * ‖f x‖ ^ t) (ENNReal.ofReal q) μ := by
    rw [← eLpNorm_norm f hf]
    congr 1
    ext x
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]
    simp
  rw [key]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := ENNReal.ofReal (r / (1 - t)))
    (q := ENNReal.ofReal (s / t)) (r := ENNReal.ofReal q) (fun u v : ℝ => u * v) 1
    continuous_mul hf1 hf2 (Eventually.of_forall fun x => by simp [norm_mul])
  rw [eLpNorm_norm_rpow f hf h1t, eLpNorm_norm_rpow f hf ht₀,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hb.le, div_mul_cancel₀ _ h1t.ne',
    div_mul_cancel₀ _ ht₀.ne'] at h
  simpa using h

end Interpolation

/-! ### Elementary inequalities in `ℝ≥0∞` -/

/-- Absorption: from `X ^ γ ≤ A * X ^ c` with `X < ∞` and `0 ≤ c < γ`, get
`X ≤ A ^ (γ - c)⁻¹`. -/
private lemma ennreal_absorb {X A : ℝ≥0∞} {γ c : ℝ} (hX : X ≠ ⊤) (hc : 0 ≤ c) (hcγ : c < γ)
    (h : X ^ γ ≤ A * X ^ c) : X ≤ A ^ (γ - c)⁻¹ := by
  rcases eq_or_ne X 0 with rfl | hX0
  · exact zero_le
  have hβ : 0 < γ - c := by linarith
  have h1 : X ^ (γ - c) * X ^ c ≤ A * X ^ c := by
    rwa [← ENNReal.rpow_add _ _ hX0 hX, sub_add_cancel]
  have h2 : X ^ (γ - c) ≤ A :=
    (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX0) hX).ne'
      (ENNReal.rpow_ne_top_of_nonneg hc hX)).1 h1
  calc X = (X ^ (γ - c)) ^ (γ - c)⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hβ.ne', ENNReal.rpow_one]
    _ ≤ A ^ (γ - c)⁻¹ := ENNReal.rpow_le_rpow h2 (inv_nonneg.2 hβ.le)

/-- Combining an interpolation inequality with a Gagliardo–Nirenberg bound at the endpoint. -/
private lemma ennreal_transfer {Xq Xr Xs Y K : ℝ≥0∞} {θ θs : ℝ} (hθ : 0 ≤ θ) (hθθs : θ ≤ θs)
    (hθs : θs ≤ 1)
    (hint : Xq ≤ Xr ^ (1 - θ / θs) * Xs ^ (θ / θs))
    (hs : Xs ≤ K * Xr ^ (1 - θs) * Y ^ θs) :
    Xq ≤ K ^ (θ / θs) * Xr ^ (1 - θ) * Y ^ θ := by
  rcases hθ.eq_or_lt with rfl | hθ'
  · simpa using hint
  have hθs0 : 0 < θs := hθ'.trans_le hθθs
  set l := θ / θs with hl
  have hl0 : 0 ≤ l := div_nonneg hθ hθs0.le
  have hl1 : l ≤ 1 := (div_le_one hθs0).2 hθθs
  have hlθ : θs * l = θ := by rw [hl]; field_simp
  clear_value l
  calc Xq ≤ Xr ^ (1 - l) * Xs ^ l := hint
    _ ≤ Xr ^ (1 - l) * (K * Xr ^ (1 - θs) * Y ^ θs) ^ l := by gcongr
    _ = K ^ l * (Xr ^ (1 - l) * Xr ^ ((1 - θs) * l)) * Y ^ (θs * l) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hl0, ENNReal.mul_rpow_of_nonneg _ _ hl0,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        ring
    _ = K ^ l * Xr ^ (1 - θ) * Y ^ θ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith)
          (mul_nonneg (by linarith) hl0), hlθ,
          show 1 - l + (1 - θs) * l = 1 - θ by linear_combination (-1 : ℝ) * hlθ]


section Smooth

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Mathlib's Sobolev inequality `‖g‖_{L^s} ≤ K ‖Dg‖_{L^p}`, `s⁻¹ = p⁻¹ - n⁻¹`, with real
exponents. -/
private lemma sobolev_ofReal {p s : ℝ} (hp : 1 ≤ p) (hn : 0 < finrank ℝ E) (hs : 0 < s)
    (hps : s⁻¹ = p⁻¹ - (finrank ℝ E : ℝ)⁻¹) {g : E → F} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    eLpNorm g (ENNReal.ofReal s) μ ≤
      eLpNormLESNormFDerivOfEqInnerConst μ p * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ := by
  have hp0 : 0 ≤ p := by linarith
  have hs0 : 0 ≤ s := hs.le
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hg hgc (p := p.toNNReal) (p' := s.toNNReal)
    (by rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal hp) hn
    (by rw [NNReal.coe_inv, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hp0]; exact hps)
  rwa [Real.coe_toNNReal _ hp0] at h

/-- The power trick: apply the `L¹` Sobolev inequality to `‖g‖ ^ γ`, `γ > 1`, and Hölder:
`‖g‖_{n'γ}^γ ≤ C γ ‖g‖_{p'(γ-1)}^{γ-1} ‖Dg‖_p` with `n' = n/(n-1)`, `p' = p/(p-1)`. -/
private lemma power_estimate (hn : 2 ≤ finrank ℝ E) {p γ : ℝ} (hp : 1 < p) (hγ : 1 < γ)
    {g : E → F} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    eLpNorm g (ENNReal.ofReal ((NNReal.conjExponent (finrank ℝ E) : ℝ) * γ)) μ ^ γ ≤
      (eLpNormLESNormFDerivOneConst μ (NNReal.conjExponent (finrank ℝ E)) * ENNReal.ofReal γ) *
        (eLpNorm g (ENNReal.ofReal (p / (p - 1) * (γ - 1))) μ ^ (γ - 1) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ) := by
  set n' : ℝ≥0 := NNReal.conjExponent (finrank ℝ E)
  have hn1 : (1 : ℝ≥0) < finrank ℝ E := by exact_mod_cast (by omega : 1 < finrank ℝ E)
  have hconj : NNReal.HolderConjugate (finrank ℝ E) n' := NNReal.HolderConjugate.conjExponent hn1
  set w : E → ℝ := fun x => ‖g x‖ ^ γ with hw_def
  have hw : ContDiff ℝ 1 w := hg.norm_rpow hγ
  have hwc : HasCompactSupport w :=
    hgc.comp_left (g := fun v : F => ‖v‖ ^ γ) (by simp [Real.zero_rpow (by linarith : γ ≠ 0)])
  have hgm : AEStronglyMeasurable g μ := hg.continuous.aestronglyMeasurable
  have hDgm : AEStronglyMeasurable (fderiv ℝ g) μ :=
    (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have h1 := eLpNorm_le_eLpNorm_fderiv_one μ hw hwc hconj
  rw [hw_def, eLpNorm_norm_rpow g hgm (by linarith : 0 < γ), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  have hpt : ∀ x, ‖fderiv ℝ w x‖ ≤ γ * (‖g x‖ ^ (γ - 1) * ‖fderiv ℝ g x‖) := fun x => by
    have := norm_fderiv_norm_rpow_le (hg.differentiable one_ne_zero) (x := x) hγ
    simpa only [mul_assoc] using this
  have hf1 : AEStronglyMeasurable (fun x => ‖g x‖ ^ (γ - 1)) μ :=
    (hgm.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hp1 : 0 < p - 1 := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one, ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring
  calc eLpNorm (fderiv ℝ w) 1 μ
      ≤ eLpNorm (fun x => γ * (‖g x‖ ^ (γ - 1) * ‖fderiv ℝ g x‖)) 1 μ :=
        eLpNorm_mono_real (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable hpt
    _ = ENNReal.ofReal γ * eLpNorm (fun x => ‖g x‖ ^ (γ - 1) * ‖fderiv ℝ g x‖) 1 μ := by
        have := eLpNorm_const_smul γ (fun x => ‖g x‖ ^ (γ - 1) * ‖fderiv ℝ g x‖) 1 μ
        rw [Real.eNorm_eq_ofReal (by linarith : 0 ≤ γ)] at this
        rw [← this]
        rfl
    _ ≤ ENNReal.ofReal γ * (eLpNorm (fun x => ‖g x‖ ^ (γ - 1)) (ENNReal.ofReal (p / (p - 1))) μ *
          eLpNorm (fun x => ‖fderiv ℝ g x‖) (ENNReal.ofReal p) μ) := by
        gcongr
        simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (r := 1)
          (fun u v : ℝ => u * v) 1 continuous_mul hf1 hDgm.norm
          (Eventually.of_forall fun x => by simp [norm_mul])
    _ = _ := by
        rw [eLpNorm_norm_rpow g hgm (by linarith : 0 < γ - 1), eLpNorm_norm _ hDgm,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Exponent bookkeeping for the power trick (case `p ≥ n`): with `γ = 1 + r + q`,
`s = n' γ` and `t = p' (γ - 1)`, the exponent `t` lies between `r` and `s`
(`t⁻¹ = (1 - κ) r⁻¹ + κ s⁻¹`), `q ≤ s`, and with `β = γ - κ (γ - 1)` the exponent `s` satisfies
the scaling relation with `θs = β⁻¹`. -/
private lemma powerTrick_exponents {N ν p q r : ℝ} (hN : 2 ≤ N) (hpN : N ≤ p) (hr : 0 < r)
    (hq : 0 < q) (hν : N⁻¹ + ν⁻¹ = 1) :
    ∃ γ κ : ℝ, 1 < γ ∧ 0 ≤ κ ∧ κ ≤ 1 ∧ q ≤ ν * γ ∧ 0 < ν * γ ∧
      (p / (p - 1) * (γ - 1))⁻¹ = (1 - κ) * r⁻¹ + κ * (ν * γ)⁻¹ ∧
      (ν * γ)⁻¹ = (γ - κ * (γ - 1))⁻¹ * (p⁻¹ - N⁻¹) + (1 - (γ - κ * (γ - 1))⁻¹) * r⁻¹ := by
  have hNinv : N⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
  have hNinv0 : 0 < N⁻¹ := inv_pos.2 (by linarith)
  have hν0 : 0 < ν := inv_pos.1 (by linarith)
  have hν1 : 1 ≤ ν := (inv_le_one₀ hν0).1 (by linarith)
  have hp1 : 1 < p := by linarith
  set γ : ℝ := 1 + r + q with hγ_def
  have hγ : 1 < γ := by linarith
  refine ⟨γ, (r⁻¹ - (p / (p - 1) * (γ - 1))⁻¹) / (r⁻¹ - (ν * γ)⁻¹), hγ, ?_⟩
  clear_value γ
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = ν * γ := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = p / (p - 1) * (γ - 1) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = r⁻¹ := ⟨_, rfl⟩
  rw [← hs_def, ← ht_def, ← hρ_def]
  have hs0 : 0 < s := by rw [hs_def]; positivity
  have hp10 : 0 < p - 1 := by linarith
  have hγ10 : 0 < γ - 1 := by linarith
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have hρ0 : 0 < ρ := by rw [hρ_def]; exact inv_pos.2 hr
  have hpinv : p⁻¹ ≤ N⁻¹ := inv_anti₀ (by linarith) hpN
  have hpinv0 : 0 < p⁻¹ := inv_pos.2 (by linarith)
  have hσγ : s⁻¹ * γ = 1 - N⁻¹ := by
    rw [hs_def, mul_inv, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]; linarith
  have hτγ : t⁻¹ * (γ - 1) = 1 - p⁻¹ := by
    rw [ht_def]
    field_simp
  have hσ0 : 0 < s⁻¹ := inv_pos.2 hs0
  have hτ0 : 0 < t⁻¹ := inv_pos.2 ht0
  have hργ : 1 < ρ * (γ - 1) := by
    rw [hρ_def, ← div_eq_inv_mul, one_lt_div hr]; linarith
  have hσρ : s⁻¹ < ρ := by nlinarith
  have hτρ : t⁻¹ ≤ ρ := by nlinarith
  have hστ : s⁻¹ ≤ t⁻¹ := by nlinarith
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = (ρ - t⁻¹) / (ρ - s⁻¹) := ⟨_, rfl⟩
  rw [← hκ_def]
  have hκ0 : 0 ≤ κ := by rw [hκ_def]; exact div_nonneg (by linarith) (by linarith)
  have hκ1 : κ ≤ 1 := by rw [hκ_def]; exact (div_le_one (by linarith)).2 (by linarith)
  have hκ : κ * (ρ - s⁻¹) = ρ - t⁻¹ := by
    rw [hκ_def, div_mul_cancel₀ _ (by linarith)]
  have hτκ : t⁻¹ = (1 - κ) * ρ + κ * s⁻¹ := by linear_combination hκ
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = γ - κ * (γ - 1) := ⟨_, rfl⟩
  rw [← hβ_def]
  have hβ0 : 0 < β := by rw [hβ_def]; nlinarith
  have hββ : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0.ne'
  have hscalβ : s⁻¹ * β = (p⁻¹ - N⁻¹) + (β - 1) * ρ := by
    rw [hβ_def]
    linear_combination hσγ - hτγ + (γ - 1) * hτκ
  have hqs : q ≤ s := by
    have : γ ≤ ν * γ := le_mul_of_one_le_left (by linarith) hν1
    linarith [hs_def]
  refine ⟨hκ0, hκ1, hqs, hs0, hτκ, ?_⟩
  rw [show s⁻¹ = s⁻¹ * β * β⁻¹ by rw [mul_assoc, hββ, mul_one], hscalβ]
  linear_combination ρ * hββ

/-- The endpoint estimate: there is an exponent `s` (with `s ≥ q`, encoded by `θ ≤ θs`) at which
the Gagliardo–Nirenberg inequality holds with the scaling-correct power `θs`. For `p < n` this is
Sobolev (`s = p*`, `θs = 1`); for `p ≥ n` it is the power trick with absorption. -/
private lemma exists_endpoint (hn : 2 ≤ finrank ℝ E) {p q r θ : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    (hq : 0 < q) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (finrank ℝ E : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ s θs : ℝ, ∃ K : ℝ≥0∞, 0 < s ∧ 0 < θs ∧ θ ≤ θs ∧ θs ≤ 1 ∧ K ≠ ⊤ ∧
      s⁻¹ = θs * (p⁻¹ - (finrank ℝ E : ℝ)⁻¹) + (1 - θs) * r⁻¹ ∧
      ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g →
        eLpNorm g (ENNReal.ofReal s) μ ≤
          K * eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θs) *
            eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θs := by
  have hN : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  rcases lt_or_ge p (finrank ℝ E) with hpN | hpN
  · -- `p < n`: Sobolev
    have ha : 0 < p⁻¹ - (finrank ℝ E : ℝ)⁻¹ := sub_pos.2 (inv_strictAnti₀ (by linarith) hpN)
    refine ⟨(p⁻¹ - (finrank ℝ E : ℝ)⁻¹)⁻¹, 1, eLpNormLESNormFDerivOfEqInnerConst μ p,
      inv_pos.2 ha, one_pos, hθ₁, le_rfl, ENNReal.coe_ne_top, by simp, fun g hg hgc => ?_⟩
    simpa using sobolev_ofReal μ hp (by omega) (inv_pos.2 ha) (by rw [inv_inv]) hg hgc
  -- `p ≥ n`: power trick
  have hp1 : 1 < p := by linarith
  have hn1 : (1 : ℝ≥0) < finrank ℝ E := by exact_mod_cast (by omega : 1 < finrank ℝ E)
  have hconj := (NNReal.HolderConjugate.conjExponent hn1).coe
  have hν : (finrank ℝ E : ℝ)⁻¹ + (NNReal.conjExponent (finrank ℝ E) : ℝ)⁻¹ = 1 := by
    simpa using hconj.inv_add_inv_eq_one
  obtain ⟨γ, κ, hγ, hκ0, hκ1, hqs, hs0, hτκ, hscal⟩ := powerTrick_exponents hN hpN hr hq hν
  set ν : ℝ := (NNReal.conjExponent (finrank ℝ E) : ℝ)
  set β := γ - κ * (γ - 1) with hβ_def
  have hγ10 : 0 < γ - 1 := by linarith
  have hβ0 : 0 < β := by rw [hβ_def]; nlinarith
  set A : ℝ≥0∞ := eLpNormLESNormFDerivOneConst μ (NNReal.conjExponent (finrank ℝ E)) *
    ENNReal.ofReal γ with hA_def
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  refine ⟨ν * γ, β⁻¹, A ^ β⁻¹, hs0, inv_pos.2 hβ0, ?_, inv_le_one_of_one_le₀ (by nlinarith),
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hβ0.le) hA, hscal, fun g hg hgc => ?_⟩
  · -- `θ ≤ θs`, from `s ≥ q`
    have hsq : (ν * γ)⁻¹ ≤ q⁻¹ := inv_anti₀ hq hqs
    have hdiff : q⁻¹ - (ν * γ)⁻¹ =
        (θ - β⁻¹) * ((p⁻¹ - (finrank ℝ E : ℝ)⁻¹) - r⁻¹) := by
      linear_combination hpqr - hscal
    have hpinv : p⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹ := inv_anti₀ (by linarith) hpN
    have haρ : (p⁻¹ - (finrank ℝ E : ℝ)⁻¹) - r⁻¹ < 0 := by
      have := inv_pos.2 hr; linarith
    by_contra h
    have := mul_neg_of_pos_of_neg (sub_pos.2 (not_le.1 h)) haρ
    linarith
  -- the estimate for a given `g`
  have hgm : AEStronglyMeasurable g μ := hg.continuous.aestronglyMeasurable
  have hXs : eLpNorm g (ENNReal.ofReal (ν * γ)) μ ≠ ⊤ :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).eLpNorm_ne_top
  have hpow := power_estimate μ hn hp1 hγ hg hgc
  set Xs := eLpNorm g (ENNReal.ofReal (ν * γ)) μ
  set Xr := eLpNorm g (ENNReal.ofReal r) μ
  set Xt := eLpNorm g (ENNReal.ofReal (p / (p - 1) * (γ - 1))) μ
  set Y := eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ
  have hint : Xt ≤ Xr ^ (1 - κ) * Xs ^ κ :=
    eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hgm hr hs0 hκ0 hκ1 hτκ
  have h2 : Xs ^ γ ≤ (A * Xr ^ ((1 - κ) * (γ - 1)) * Y) * Xs ^ (κ * (γ - 1)) := by
    calc Xs ^ γ ≤ A * (Xt ^ (γ - 1) * Y) := hpow
      _ ≤ A * ((Xr ^ (1 - κ) * Xs ^ κ) ^ (γ - 1) * Y) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hγ10.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        ring
  have h3 := ennreal_absorb hXs (mul_nonneg hκ0 hγ10.le) (by nlinarith) h2
  rw [← hβ_def] at h3
  refine h3.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hβ0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hβ0.le), ← ENNReal.rpow_mul,
    show (1 - κ) * (γ - 1) = β - 1 by rw [hβ_def]; ring, sub_mul,
    mul_inv_cancel₀ hβ0.ne', one_mul]

/-- **Gagliardo–Nirenberg inequality** for `C¹` functions with compact support on a normed space
`E` of dimension `n ≥ 2` with Haar measure, values in a real inner product space `F`:
if `1 ≤ p`, `0 < r`, `0 < q`, `0 ≤ θ ≤ 1` and `q⁻¹ = θ (p⁻¹ - n⁻¹) + (1 - θ) r⁻¹`, then
`‖g‖_q ≤ C ‖g‖_r^{1-θ} ‖Dg‖_p^θ`. -/
theorem exists_eLpNorm_le_gagliardoNirenberg_inner (hn : 2 ≤ finrank ℝ E) {p q r θ : ℝ}
    (hp : 1 ≤ p) (hr : 0 < r) (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (finrank ℝ E : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ C : ℝ≥0, ∀ g : E → F, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g (ENNReal.ofReal q) μ ≤
        C * eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θ) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θ := by
  obtain ⟨s, θs, K, hs, hθs0, hθθs, hθs1, hK, hscal, hest⟩ :=
    exists_endpoint (F := F) μ hn hp hr hq hθ₁ hpqr
  refine ⟨(K ^ (θ / θs)).toNNReal, fun g hg hgc => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hθ₀ hθs0.le) hK)]
  refine ennreal_transfer hθ₀ hθθs hθs1 ?_ (hest g hg hgc)
  refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hg.continuous.aestronglyMeasurable hr hs
    (div_nonneg hθ₀ hθs0.le) ((div_le_one hθs0).2 hθθs) ?_
  rw [hpqr, hscal]
  field_simp
  ring

end Smooth

/-! ### From compact support to `C¹ ∩ Lᵖ ∩ Lʳ` -/

/-- Fatou-type closure: an a.e. limit inherits a bound which holds along the sequence. -/
private lemma eLpNorm_le_of_tendsto_ae {α G : Type*} {m : MeasurableSpace α} {ν : Measure α}
    [NormedAddCommGroup G] {f : ℕ → α → G} {g : α → G} {q : ℝ≥0∞} {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hf : ∀ k, AEStronglyMeasurable (f k) ν) (hg : AEStronglyMeasurable g ν)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    (hB : Tendsto B atTop (𝓝 b)) (hbound : ∀ k, eLpNorm (f k) q ν ≤ B k) :
    eLpNorm g q ν ≤ b :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm hf g hg hlim).trans
    ((liminf_le_liminf (Eventually.of_forall hbound)).trans hB.liminf_eq.le)

/-- Convergence of the right-hand side `C X^(1-θ) (Y + εₖ)^θ` when `εₖ → 0`. -/
private lemma tendsto_gn_rhs {C X Y : ℝ≥0∞} {ε : ℕ → ℝ≥0∞} {θ : ℝ} (hθ₁ : θ ≤ 1)
    (hC : C ≠ ⊤) (hX : X ≠ ⊤) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => C * X ^ (1 - θ) * (Y + ε k) ^ θ) atTop (𝓝 (C * X ^ (1 - θ) * Y ^ θ)) := by
  have h1 : Tendsto (fun k => Y + ε k) atTop (𝓝 Y) := by
    simpa using (tendsto_const_nhds (x := Y)).add hε
  exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto Y).comp h1)
    (Or.inr (ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by linarith) hX)))

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A Gagliardo–Nirenberg bound for `C¹` functions with compact support extends, with the same
constant, to `C¹` functions in `Lᵖ ∩ Lʳ` (cut off with `χ(x/R)`, `R → ∞`). -/
theorem eLpNorm_le_gagliardoNirenberg_of_memLp_of_hasCompactSupport {p q r θ : ℝ} (hp : 1 ≤ p)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {C : ℝ≥0}
    (hC : ∀ g : E → G, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g (ENNReal.ofReal q) μ ≤
        C * eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θ) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θ)
    {g : E → G} (hg : ContDiff ℝ 1 g) (hgp : MemLp g (ENNReal.ofReal p) μ)
    (hgr : MemLp g (ENNReal.ofReal r) μ) :
    eLpNorm g (ENNReal.ofReal q) μ ≤
      C * eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θ) *
        eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θ := by
  -- a fixed bump function and the bound on its derivative
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 1 (χ : E → ℝ) := χ.contDiff
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖fderiv ℝ (χ : E → ℝ) x‖ ≤ M :=
    (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the cut-off functions `fₖ = χ(cₖ x) g(x)`, `cₖ = 1/(k+1)`
  set c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hc_def
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  let η : ℕ → E → ℝ := fun k x => χ (c k • x)
  let f : ℕ → E → G := fun k x => η k x • g x
  have hη : ∀ k, ContDiff ℝ 1 (η k) := fun k => hχ.comp (contDiff_id.const_smul (c k))
  have hf : ∀ k, ContDiff ℝ 1 (f k) := fun k => (hη k).smul hg
  have hfc : ∀ k, HasCompactSupport (f k) := fun k =>
    HasCompactSupport.smul_right (f' := g)
      (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (c k) (hc0 k).ne'))
  have hη1 : ∀ k x, ‖η k x‖ ≤ 1 := fun k x => by
    rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]; exact χ.le_one
  -- derivative bound
  have hDη : ∀ k x, ‖fderiv ℝ (η k) x‖ ≤ M * c k := fun k x => by
    have h := ((hχ.differentiable one_ne_zero) (c k • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (c k))
    rw [show η k = (χ : E → ℝ) ∘ HSMul.hSMul (c k) from rfl, h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    · exact hM _
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 k)]
      exact mul_le_of_le_one_right (hc0 k).le ContinuousLinearMap.norm_id_le
  have hDf : ∀ k x, ‖fderiv ℝ (f k) x‖ ≤ ‖fderiv ℝ g x‖ + M * c k * ‖g x‖ := fun k x => by
    have h := ((hη k).differentiable one_ne_zero x).hasFDerivAt.smul
      ((hg.differentiable one_ne_zero x).hasFDerivAt)
    rw [show f k = η k • g from rfl, h.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    gcongr
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hη1 k x))
    · exact hDη k x
  -- the bounds along the sequence
  set Xr := eLpNorm g (ENNReal.ofReal r) μ
  set Xp := eLpNorm g (ENNReal.ofReal p) μ
  set Y := eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hgm : AEStronglyMeasurable g μ := hg.continuous.aestronglyMeasurable
  have hbound : ∀ k, eLpNorm (f k) (ENNReal.ofReal q) μ ≤
      C * Xr ^ (1 - θ) * (Y + ENNReal.ofReal (M * c k) * Xp) ^ θ := fun k => by
    refine (hC (f k) (hf k) (hfc k)).trans ?_
    have hr' : eLpNorm (f k) (ENNReal.ofReal r) μ ≤ Xr :=
      eLpNorm_mono (hf k).continuous.aestronglyMeasurable fun x => by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hη1 k x)
    have hY' : eLpNorm (fderiv ℝ (f k)) (ENNReal.ofReal p) μ ≤
        Y + ENNReal.ofReal (M * c k) * Xp := by
      calc eLpNorm (fderiv ℝ (f k)) (ENNReal.ofReal p) μ
          ≤ eLpNorm ((fun x => ‖fderiv ℝ g x‖) + fun x => (M * c k) • ‖g x‖)
              (ENNReal.ofReal p) μ :=
            eLpNorm_mono_real ((hf k).continuous_fderiv one_ne_zero).aestronglyMeasurable
              fun x => by simpa [smul_eq_mul] using hDf k x
        _ ≤ eLpNorm (fun x => ‖fderiv ℝ g x‖) (ENNReal.ofReal p) μ +
              eLpNorm (fun x => (M * c k) • ‖g x‖) (ENNReal.ofReal p) μ := eLpNorm_add_le hp1
        _ = Y + ENNReal.ofReal (M * c k) * Xp := by
            rw [eLpNorm_norm _ (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable]
            congr 1
            rw [show (fun x => (M * c k) • ‖g x‖) = (M * c k) • fun x => ‖g x‖ from rfl,
              eLpNorm_const_smul, eLpNorm_norm _ hgm,
              Real.eNorm_eq_ofReal (mul_nonneg hM0 (hc0 k).le)]
    have hθ₁' : 0 ≤ 1 - θ := by linarith
    gcongr
  refine eLpNorm_le_of_tendsto_ae (fun k => (hf k).continuous.aestronglyMeasurable) hgm ?_
    (tendsto_gn_rhs hθ₁ ENNReal.coe_ne_top hgr.eLpNorm_ne_top ?_) hbound
  · -- pointwise convergence: `fₖ = g` near any point for `k` large
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    have hx : ‖x‖ ≤ (k : ℝ) + 1 := by
      have := (Nat.le_ceil ‖x‖).trans (Nat.cast_le.2 hk); linarith
    have : χ (c k • x) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 k), hc_def]
      change 1 / ((k : ℝ) + 1) * ‖x‖ ≤ 1
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact hx)
    simp [f, η, this]
  · -- `εₖ → 0`
    have h1 : Tendsto (fun k => ENNReal.ofReal (M * c k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa [hc_def] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hgp.eLpNorm_ne_top)

end Cutoff

/-! ### Finite-dimensional targets -/

section FiniteDimensionalTarget

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Gagliardo–Nirenberg inequality** for `C¹` functions with compact support on a normed space
`E` of dimension `n ≥ 2` with Haar measure, values in a finite-dimensional normed space `G`:
if `1 ≤ p`, `0 < r`, `0 < q`, `0 ≤ θ ≤ 1` and `q⁻¹ = θ (p⁻¹ - n⁻¹) + (1 - θ) r⁻¹`, then
`‖g‖_q ≤ C ‖g‖_r^{1-θ} ‖Dg‖_p^θ`. -/
theorem exists_eLpNorm_le_gagliardoNirenberg (hn : 2 ≤ finrank ℝ E) {p q r θ : ℝ} (hp : 1 ≤ p)
    (hr : 0 < r) (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (finrank ℝ E : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ C : ℝ≥0, ∀ g : E → G, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g (ENNReal.ofReal q) μ ≤
        C * eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θ) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θ := by
  let G' := EuclideanSpace ℝ (Fin (finrank ℝ G))
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_gagliardoNirenberg_inner (F := G') μ hn hp hr hq hθ₀ hθ₁ hpqr
  let e : G ≃L[ℝ] G' := toEuclidean
  set C₁ : ℝ≥0 := ‖(e.symm : G' →L[ℝ] G)‖₊
  set C₂ : ℝ≥0 := ‖(e : G →L[ℝ] G')‖₊
  refine ⟨C₁ * C * C₂, fun g hg hgc => ?_⟩
  let v : E → G' := e ∘ g
  have hv : ContDiff ℝ 1 v := e.contDiff.comp hg
  have hvc : HasCompactSupport v := hgc.comp_left e.map_zero
  have hDv : ∀ x, ‖fderiv ℝ v x‖ ≤ C₂ * ‖fderiv ℝ g x‖ := fun x => by
    rw [fderiv_comp x e.differentiableAt (hg.differentiable one_ne_zero x), e.fderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have h1 : eLpNorm g (ENNReal.ofReal q) μ ≤ C₁ * eLpNorm v (ENNReal.ofReal q) μ := by
    have : g = e.symm ∘ v := by ext x; simp [v]
    rw [this]
    exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (e.symm.continuous.comp hv.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => (e.symm : G' →L[ℝ] G).le_opNNNorm _) _
  have h2 : eLpNorm v (ENNReal.ofReal r) μ ≤ C₂ * eLpNorm g (ENNReal.ofReal r) μ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hv.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (e : G →L[ℝ] G').le_opNNNorm _) _
  have h3 : eLpNorm (fderiv ℝ v) (ENNReal.ofReal p) μ ≤
      C₂ * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        have := hDv x; rw [← NNReal.coe_le_coe]; simpa using this) _
  have hθ₁' : 0 ≤ 1 - θ := by linarith
  calc eLpNorm g (ENNReal.ofReal q) μ ≤ C₁ * eLpNorm v (ENNReal.ofReal q) μ := h1
    _ ≤ C₁ * (C * (C₂ * eLpNorm g (ENNReal.ofReal r) μ) ^ (1 - θ) *
          (C₂ * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ) ^ θ) := by
        gcongr
        exact (hC v hv hvc).trans (by gcongr)
    _ = (C₁ * C * ((C₂ : ℝ≥0∞) ^ (1 - θ) * (C₂ : ℝ≥0∞) ^ θ)) *
          eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θ) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁', ENNReal.mul_rpow_of_nonneg _ _ hθ₀]
        ring
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hθ₁' hθ₀, sub_add_cancel, ENNReal.rpow_one]
        push_cast
        ring

/-- **Gagliardo–Nirenberg inequality** for `C¹` functions in `Lᵖ ∩ Lʳ` (no support condition),
values in a finite-dimensional normed space. -/
theorem exists_eLpNorm_le_gagliardoNirenberg_of_memLp (hn : 2 ≤ finrank ℝ E) {p q r θ : ℝ}
    (hp : 1 ≤ p) (hr : 0 < r) (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (finrank ℝ E : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ C : ℝ≥0, ∀ g : E → G, ContDiff ℝ 1 g → MemLp g (ENNReal.ofReal p) μ →
      MemLp g (ENNReal.ofReal r) μ →
      eLpNorm g (ENNReal.ofReal q) μ ≤
        C * eLpNorm g (ENNReal.ofReal r) μ ^ (1 - θ) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) μ ^ θ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_gagliardoNirenberg (G := G) μ hn hp hr hq hθ₀ hθ₁ hpqr
  exact ⟨C, fun g hg hgp hgr =>
    eLpNorm_le_gagliardoNirenberg_of_memLp_of_hasCompactSupport hp hθ₀ hθ₁ hC hg hgp hgr⟩

end FiniteDimensionalTarget

/-! ### Euclidean space and Sobolev functions -/

section Euclidean

open DeGiorgi

/-- **Gagliardo–Nirenberg inequality on `ℝᵈ`**, `d ≥ 2`, for real `C¹` functions with compact
support: if `1 ≤ p`, `0 < r`, `0 < q`, `0 ≤ θ ≤ 1` and `q⁻¹ = θ (p⁻¹ - d⁻¹) + (1 - θ) r⁻¹`, then
`‖g‖_{L^q} ≤ C ‖g‖_{L^r}^{1-θ} ‖Dg‖_{L^p}^θ`. -/
theorem exists_eLpNorm_le_gagliardoNirenberg_euclidean {d : ℕ} (hd : 2 ≤ d) {p q r θ : ℝ}
    (hp : 1 ≤ p) (hr : 0 < r) (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (d : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ C : ℝ≥0, ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g (ENNReal.ofReal q) volume ≤
        C * eLpNorm g (ENNReal.ofReal r) volume ^ (1 - θ) *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) volume ^ θ :=
  exists_eLpNorm_le_gagliardoNirenberg volume (by simpa using hd) hp hr hq hθ₀ hθ₁
    (by simpa using hpqr)

/-- The norm of a linear form on `ℝᵈ` is at most `‖v‖ + ∑ᵢ |L eᵢ - vᵢ|`. -/
private lemma norm_le_norm_add_sum_abs {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖L‖ ≤ ‖v‖ + ∑ i, |L (EuclideanSpace.single i 1) - v i| := by
  have hM : ‖L - innerSL ℝ v‖ ≤ ∑ i, |L (EuclideanSpace.single i 1) - v i| := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ => abs_nonneg _) fun w => ?_
    have hw : (L - innerSL ℝ v) w = ∑ i, w i * (L (EuclideanSpace.single i 1) - v i) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
      simp [map_sum, EuclideanSpace.inner_single_right, mul_sub, Finset.sum_sub_distrib]
    rw [hw, Real.norm_eq_abs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    gcongr
    simpa using PiLp.norm_apply_le w i
  calc ‖L‖ = ‖innerSL ℝ v + (L - innerSL ℝ v)‖ := by rw [add_sub_cancel]
    _ ≤ ‖innerSL ℝ v‖ + ‖L - innerSL ℝ v‖ := norm_add_le _ _
    _ ≤ _ := by rw [innerSL_apply_norm]; gcongr

/-- **Gagliardo–Nirenberg inequality for Sobolev functions on `ℝᵈ`**, `d ≥ 2`: if `1 ≤ p`,
`1 ≤ r`, `0 < q`, `0 ≤ θ ≤ 1`, `q⁻¹ = θ (p⁻¹ - d⁻¹) + (1 - θ) r⁻¹`, and `u ∈ Lᵖ ∩ Lʳ` has weak
gradient `G ∈ Lᵖ` on `ℝᵈ`, then `‖u‖_q ≤ C ‖u‖_r^{1-θ} ‖G‖_p^θ`. (The hypothesis `u ∈ Lᵖ`
is used for the cut-off at infinity.) -/
theorem exists_eLpNorm_le_gagliardoNirenberg_of_hasWeakGrad {d : ℕ} (hd : 2 ≤ d) {p q r θ : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (d : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ C : ℝ≥0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      HasWeakGrad G u univ → MemLp G (ENNReal.ofReal p) volume →
      MemLp u (ENNReal.ofReal p) volume → MemLp u (ENNReal.ofReal r) volume →
      eLpNorm u (ENNReal.ofReal q) volume ≤
        C * eLpNorm u (ENNReal.ofReal r) volume ^ (1 - θ) *
          eLpNorm G (ENNReal.ofReal p) volume ^ θ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_gagliardoNirenberg_of_memLp (G := ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by simpa using hd) hp
    (by linarith : (0 : ℝ) < r) hq hθ₀ hθ₁ (by simpa using hpqr)
  refine ⟨C, fun u G hG hGp hup hur => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  -- the mollifications `φₖ = ρₖ ⋆ u`
  set φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k =>
    (shrinkingBump (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    with hφ_def
  have hφ : ∀ k, ContDiff ℝ 1 (φ k) := fun k =>
    (contDiff_mollify (hup.locallyIntegrable hp1) k).of_le (by exact_mod_cast le_top)
  have hφp : ∀ k, MemLp (φ k) (ENNReal.ofReal p) volume := fun k =>
    (eLpNorm_normedConvolution_le _ hp hup).trans_lt hup.eLpNorm_lt_top
  have hφr' : ∀ k, eLpNorm (φ k) (ENNReal.ofReal r) volume ≤
      eLpNorm u (ENNReal.ofReal r) volume := fun k => eLpNorm_normedConvolution_le _ hr hur
  have hφr : ∀ k, MemLp (φ k) (ENNReal.ofReal r) volume := fun k =>
    (hφr' k).trans_lt hur.eLpNorm_lt_top
  -- the gradient errors `εₖᵢ = ‖∂ᵢφₖ - Gᵢ‖_p → 0`
  have hGi : ∀ i, MemLp (fun x => G x i) (ENNReal.ofReal p) volume := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hGp
  set ε : ℕ → Fin d → ℝ≥0∞ := fun k i =>
    eLpNorm (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i)
      (ENNReal.ofReal p) volume with hε_def
  have hε : ∀ i, Tendsto (fun k => ε k i) atTop (𝓝 0) := fun i =>
    tendsto_eLpNorm_fderiv_normedConvolution_sub hp hup (hGi i) (hG i)
  have hY : ∀ k, eLpNorm (fderiv ℝ (φ k)) (ENNReal.ofReal p) volume ≤
      eLpNorm G (ENNReal.ofReal p) volume + ∑ i, ε k i := fun k => by
    have hmeas : ∀ i, AEStronglyMeasurable
        (fun x => fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i) volume := fun i =>
      ((((hφ k).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).aestronglyMeasurable).sub (hGi i).aestronglyMeasurable
    calc eLpNorm (fderiv ℝ (φ k)) (ENNReal.ofReal p) volume
        ≤ eLpNorm ((fun x => ‖G x‖) + fun x =>
            ∑ i, ‖fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i‖)
            (ENNReal.ofReal p) volume :=
          eLpNorm_mono_real ((hφ k).continuous_fderiv one_ne_zero).aestronglyMeasurable
            fun x => by simpa [Real.norm_eq_abs] using norm_le_norm_add_sum_abs _ (G x)
      _ ≤ eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun x => ∑ i, ‖fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i‖)
              (ENNReal.ofReal p) volume := eLpNorm_add_le hp1
      _ ≤ eLpNorm G (ENNReal.ofReal p) volume + ∑ i, ε k i := by
          rw [eLpNorm_norm _ hGp.aestronglyMeasurable]
          gcongr
          calc eLpNorm (fun x => ∑ i, ‖fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i‖)
                (ENNReal.ofReal p) volume
              = eLpNorm (∑ i, fun x => ‖fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i‖)
                (ENNReal.ofReal p) volume := by
                congr 1; ext x; simp [Finset.sum_apply]
            _ ≤ ∑ i, eLpNorm (fun x => ‖fderiv ℝ (φ k) x (EuclideanSpace.single i 1) - G x i‖)
                (ENNReal.ofReal p) volume := eLpNorm_sum_le hp1
            _ = ∑ i, ε k i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [eLpNorm_norm _ (hmeas i)]
  -- the bound along the sequence
  have hbound : ∀ k, eLpNorm (φ k) (ENNReal.ofReal q) volume ≤
      C * eLpNorm u (ENNReal.ofReal r) volume ^ (1 - θ) *
        (eLpNorm G (ENNReal.ofReal p) volume + ∑ i, ε k i) ^ θ := fun k => by
    refine (hC (φ k) (hφ k) (hφp k) (hφr k)).trans ?_
    have : 0 ≤ 1 - θ := by linarith
    gcongr
    · exact hφr' k
    · exact hY k
  -- a.e. convergence along a subsequence, and Fatou
  have hconv : Tendsto (fun k => eLpNorm (φ k - u) (ENNReal.ofReal p) volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_normedConvolution_sub hp hup
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by simpa using (by linarith : (0 : ℝ) < p)) hconv).exists_seq_tendsto_ae
  refine eLpNorm_le_of_tendsto_ae (f := fun k => φ (ns k))
    (fun k => (hφ _).continuous.aestronglyMeasurable) hup.aestronglyMeasurable hae
    (tendsto_gn_rhs hθ₁ ENNReal.coe_ne_top hur.eLpNorm_ne_top ?_) (fun k => hbound (ns k))
  simpa using tendsto_finsetSum Finset.univ fun i _ =>
    (hε i).comp hns.tendsto_atTop

/-- `exists_eLpNorm_le_gagliardoNirenberg_of_hasWeakGrad` for a `W^{1,p}(ℝᵈ)` witness. -/
theorem exists_eLpNorm_le_gagliardoNirenberg_of_memW1pWitness {d : ℕ} (hd : 2 ≤ d)
    {p q r θ : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hpqr : q⁻¹ = θ * (p⁻¹ - (d : ℝ)⁻¹) + (1 - θ) * r⁻¹) :
    ∃ C : ℝ≥0, ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (hw : MemW1pWitness (ENNReal.ofReal p) u univ), MemLp u (ENNReal.ofReal r) volume →
      eLpNorm u (ENNReal.ofReal q) volume ≤
        C * eLpNorm u (ENNReal.ofReal r) volume ^ (1 - θ) *
          eLpNorm hw.weakGrad (ENNReal.ofReal p) volume ^ θ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_gagliardoNirenberg_of_hasWeakGrad hd hp hr hq hθ₀ hθ₁ hpqr
  exact ⟨C, fun u hw hur => hC u hw.weakGrad hw.isWeakGrad
    (by simpa using hw.weakGrad_memLp) (by simpa using hw.memLp) hur⟩

/-- **Ladyzhenskaya's inequality** in `ℝ²`, `‖g‖_{L⁴}⁴ ≤ C ‖g‖_{L²}² ‖Dg‖_{L²}²`: the case
`d = 2`, `p = r = 2`, `q = 4`, `θ = 1/2` of `exists_eLpNorm_le_gagliardoNirenberg_euclidean`. -/
theorem exists_eLpNorm_four_pow_le_ladyzhenskaya :
    ∃ C : ℝ≥0, ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g 4 volume ^ 4 ≤ C * eLpNorm g 2 volume ^ 2 * eLpNorm (fderiv ℝ g) 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_gagliardoNirenberg_euclidean le_rfl (p := 2) (q := 4)
    (r := 2) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨C ^ 4, fun g hg hgc => ?_⟩
  have h := hC g hg hgc
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 4 = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at h
  calc eLpNorm g 4 volume ^ 4
      ≤ (C * eLpNorm g 2 volume ^ (1 / 2 : ℝ) * eLpNorm (fderiv ℝ g) 2 volume ^ (1 / 2 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ zero_le h 4
    _ = _ := by rw [mul_pow, mul_pow, hsq, hsq]; push_cast; rfl

end Euclidean

end Sobolev
