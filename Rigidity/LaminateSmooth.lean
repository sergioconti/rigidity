/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.LaminateKorn
import Rigidity.TruncationSO
import Sobolev.LipschitzWeak
import Sobolev.DeGiorgi.SobolevSpace.Approximation

/-!
# Laminates, step 5: a smooth counterexample to Korn's inequality in `L¹`

Let `u` be the Lipschitz map of `exists_korn_L1_bounds`, `u = F` off the unit square `Q`. The
components of `w = u - F` are Lipschitz with compact support, their weak partial derivatives are
the a.e. partial derivatives (`Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv`), and the
mollifications `ρ_k * w_j` have partial derivatives converging in `L¹(ℝ²)`
(`DeGiorgi.tendsto_eLpNorm_fderiv_normedConvolution_sub`). Hence `u_k = F + ρ_k * w` is smooth and
`∫_Q |Du_k - Du| → 0`, which changes `∫_Q |sym Du|` and `∫_Q |Du - A|` by at most this error,
uniformly in `A` (`exists_smooth_korn_L1_bounds`, `exists_smooth_korn_L1_counterexample`, for
`n ≥ 2`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal ContDiff Convolution

noncomputable section

namespace Rigidity.Laminate

open Rigidity.CofDist

/-! ### Measurability -/

lemma measurable_mfrob {n : ℕ} {M : E n → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, Measurable fun x => M x i j) : Measurable fun x => mfrob (M x) :=
  (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hM i j).pow_const 2).sqrt

lemma measurable_toMat_fderiv {n : ℕ} (u : E n → E n) (i j : Fin n) :
    Measurable fun x => toMat (fderiv ℝ u x) i j :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.measurable.comp
    (measurable_fderiv_apply_const ℝ u (EuclideanSpace.single j 1))

/-! ### Mollification of a Lipschitz map that is linear off the square -/

section Mollify

variable {n : ℕ} {K : ℝ≥0} {u : E n → E n} {F : E n →L[ℝ] E n}

lemma box_zero_one_subset_closedBall : box (0 : Fin n → ℝ) 1 ⊆ closedBall 0 n := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have := norm_le_of_forall_abs_le x zero_le_one fun i => by
    have h1 := (hx i).1
    have h2 := (hx i).2
    simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  simpa using this

/-- The components of `u - F`. -/
def wc (u : E n → E n) (F : E n →L[ℝ] E n) (j : Fin n) (x : E n) : ℝ := (u x - F x) j

/-- Their a.e. partial derivatives. -/
def gc (u : E n → E n) (F : E n →L[ℝ] E n) (i j : Fin n) (x : E n) : ℝ :=
  fderiv ℝ (wc u F j) x (EuclideanSpace.single i 1)

/-- The mollified components. -/
def ψc (u : E n → E n) (F : E n →L[ℝ] E n) (k : ℕ) (j : Fin n) : E n → ℝ :=
  (DeGiorgi.shrinkingBump (d := n) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    wc u F j

/-- The smooth approximation `F + ρ_k * (u - F)`. -/
def uS (u : E n → E n) (F : E n →L[ℝ] E n) (k : ℕ) (x : E n) : E n :=
  F x + WithLp.toLp 2 fun j => ψc u F k j x

variable (hu : LipschitzWith K u) (hout : ∀ x ∉ box (0 : Fin n → ℝ) 1, u x = F x)
include hu

lemma lipschitzWith_wc (j : Fin n) : LipschitzWith (K + ‖F‖₊) (wc u F j) := by
  have h := hu.sub F.lipschitzWith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  refine (abs_apply_sub_le _ _ j).trans ?_
  rw [← dist_eq_norm]
  exact h.dist_le_mul x y

include hout

omit hu in
lemma wc_eq_zero {x : E n} (hx : x ∉ closedBall 0 n) (j : Fin n) : wc u F j x = 0 := by
  simp [wc, hout x fun hb => hx (box_zero_one_subset_closedBall hb)]

omit hu in
lemma hasCompactSupport_wc (j : Fin n) : HasCompactSupport (wc u F j) :=
  HasCompactSupport.intro (isCompact_closedBall 0 n) fun _ hx => wc_eq_zero hout hx j

omit hu in
lemma gc_eq_zero {x : E n} (hx : x ∉ closedBall 0 n) (i j : Fin n) : gc u F i j x = 0 := by
  have h : wc u F j =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx)
      fun y hy => wc_eq_zero hout hy j
  simp [gc, h.fderiv_eq]

lemma memLp_gc (i j : Fin n) : MemLp (gc u F i j) 1 volume := by
  rw [memLp_one_iff_integrable]
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
    (Measure.integrableOn_of_bounded (measure_closedBall_lt_top (x := (0 : E n)) (r := n)).ne
      (Sobolev.measurable_fderiv_apply_dir _).aestronglyMeasurable
      (M := (K + ‖F‖₊ : ℝ≥0)) (Eventually.of_forall fun x => ?_))
  · by_contra h
    exact hx (gc_eq_zero hout h i j)
  · rw [Real.norm_eq_abs]
    exact Sobolev.LipschitzWith.abs_fderiv_single_le (lipschitzWith_wc hu j) x i

lemma memLp_wc (j : Fin n) : MemLp (wc u F j) 1 volume :=
  (lipschitzWith_wc hu j).continuous.memLp_of_hasCompactSupport (hasCompactSupport_wc hout j)

omit hout in
lemma contDiff_ψc (k : ℕ) (j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (ψc u F k j) :=
  (DeGiorgi.shrinkingBump (d := n) k).hasCompactSupport_normed.contDiff_convolution_left _
    (DeGiorgi.shrinkingBump (d := n) k).contDiff_normed
    (lipschitzWith_wc hu j).continuous.locallyIntegrable

omit hout in
lemma contDiff_uS (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (uS u F k) :=
  F.contDiff.add (contDiff_euclidean.2 fun j => by simpa using contDiff_ψc hu k j)

omit hout in
lemma toMat_fderiv_uS (k : ℕ) (x : E n) (i j : Fin n) :
    toMat (fderiv ℝ (uS u F k) x) j i =
      toMat F j i + fderiv ℝ (ψc u F k j) x (EuclideanSpace.single i 1) := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) fun y => (WithLp.toLp 2 fun j => ψc u F k j y : E n) :=
    contDiff_euclidean.2 fun j => by simpa using contDiff_ψc hu k j
  have hd := (hψ.differentiable (by simp)) x
  have : fderiv ℝ (uS u F k) x =
      F + fderiv ℝ (fun y => (WithLp.toLp 2 fun j => ψc u F k j y : E n)) x := by
    rw [show uS u F k = fun y => F y + (WithLp.toLp 2 fun j => ψc u F k j y : E n) from rfl,
      fderiv_fun_add F.differentiableAt hd, ContinuousLinearMap.fderiv]
  rw [toMat_apply, toMat_apply, this, FunLike.coe_add, Pi.add_apply, PiLp.add_apply,
    ← Rigidity.TruncationSO.fderiv_component_apply hd]

omit hu hout in
lemma toMat_fderiv_eq {x : E n} (hx : DifferentiableAt ℝ (fun y => u y - F y) x) (i j : Fin n) :
    toMat (fderiv ℝ u x) j i = toMat F j i + gc u F i j x := by
  have hu' : u = fun y => F y + (u y - F y) := by funext y; abel
  have : fderiv ℝ u x = F + fderiv ℝ (fun y => u y - F y) x := by
    conv_lhs => rw [hu']
    rw [fderiv_fun_add F.differentiableAt hx, ContinuousLinearMap.fderiv]
  rw [toMat_apply, toMat_apply, this, FunLike.coe_add, Pi.add_apply, PiLp.add_apply,
    ← Rigidity.TruncationSO.fderiv_component_apply hx]
  rfl

/-- The `L¹(Q)` distance of the Jacobians. -/
def errS (u : E n → E n) (F : E n →L[ℝ] E n) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in box (0 : Fin n → ℝ) 1,
    ENNReal.ofReal (mfrob (toMat (fderiv ℝ (uS u F k) x) - toMat (fderiv ℝ u x)))

lemma tendsto_errS [NeZero n] : Tendsto (errS u F) atTop (𝓝 0) := by
  set e : ℕ → ℝ≥0∞ := fun k => ∑ i : Fin n, ∑ j : Fin n, eLpNorm
    (fun x => fderiv ℝ (ψc u F k j) x (EuclideanSpace.single i 1) - gc u F i j x) 1 volume
  have he : Tendsto e atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have := DeGiorgi.tendsto_eLpNorm_fderiv_normedConvolution_sub (d := n) le_rfl
      (u := wc u F j) (g := gc u F i j) (i := i) (by simpa using memLp_wc hu hout j)
      (by simpa using memLp_gc hu hout i j)
      (Sobolev.LipschitzWith.hasWeakPartialDeriv_fderiv (lipschitzWith_wc hu j) isOpen_univ i)
    simpa [ψc] using this
  -- the pointwise bound, a.e. (where `u - F` is differentiable)
  have hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ (fun y => u y - F y) x :=
    (hu.sub F.lipschitzWith).ae_differentiableAt
  have hmeas : ∀ (k : ℕ) (i j : Fin n), AEMeasurable (fun x =>
      ‖fderiv ℝ (ψc u F k j) x (EuclideanSpace.single i 1) - gc u F i j x‖ₑ) volume :=
    fun k i j => ((Sobolev.measurable_fderiv_apply_dir _).sub
      (Sobolev.measurable_fderiv_apply_dir _)).eNorm.aemeasurable
  have hle : ∀ k, errS u F k ≤ e k := by
    intro k
    calc errS u F k ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, ∑ i : Fin n, ∑ j : Fin n,
          ‖fderiv ℝ (ψc u F k j) x (EuclideanSpace.single i 1) - gc u F i j x‖ₑ := by
          refine lintegral_mono_ae ((ae_restrict_of_ae hdiff).mono fun x hx => ?_)
          rw [← ENNReal.ofReal_toReal (a := ∑ i : Fin n, ∑ j : Fin n, _) (by simp)]
          refine ENNReal.ofReal_le_ofReal ((mfrob_le_sum_abs _).trans (le_of_eq ?_))
          rw [ENNReal.toReal_sum (fun _ _ => by simp)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.toReal_sum (fun _ _ => by simp)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.sub_apply, toMat_fderiv_uS hu, toMat_fderiv_eq hx, toReal_eNorm,
            Real.norm_eq_abs]
          ring_nf
      _ ≤ ∫⁻ x, ∑ i : Fin n, ∑ j : Fin n,
          ‖fderiv ℝ (ψc u F k j) x (EuclideanSpace.single i 1) - gc u F i j x‖ₑ :=
          setLIntegral_le_lintegral _ _
      _ = e k := by
          rw [lintegral_finsetSum' _ fun i _ =>
            Finset.aemeasurable_fun_sum _ fun j _ => hmeas k i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_finsetSum' _ fun j _ => hmeas k i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hm : AEStronglyMeasurable (fun x =>
              fderiv ℝ (ψc u F k j) x (EuclideanSpace.single i 1) - gc u F i j x) volume :=
            ((Sobolev.measurable_fderiv_apply_dir _).sub
              (Sobolev.measurable_fderiv_apply_dir _)).aestronglyMeasurable
          rw [eLpNorm_one_eq_lintegral_eNorm hm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le) hle

end Mollify

/-! ### The smooth counterexample -/

/-- **Korn's inequality fails in `L¹`, smooth version**, quantitative form: for `n ≥ 2` and every
`N` there is a smooth map `u : ℝⁿ → ℝⁿ` with `∫_Q |sym Du| ≤ 7/2` and `∫_Q |Du - A| ≥ N - 1/2` for
every matrix `A`, `Q = (0,1)ⁿ`. -/
theorem exists_smooth_korn_L1_bounds {n : ℕ} (hn : 2 ≤ n) (N : ℝ) :
    ∃ u : E n → E n, ContDiff ℝ (⊤ : ℕ∞) u ∧
      ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x)))) ≤
        ENNReal.ofReal (7 / 2) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, ENNReal.ofReal (N - 1 / 2) ≤
        ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ u x) - A)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨K, u, F, hl, ho, hs, hA⟩ := exists_korn_L1_bounds hn N
  obtain ⟨k, hk⟩ := ((tendsto_errS hl ho).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2)))).exists
  refine ⟨uS u F k, contDiff_uS hl k, ?_, fun A => ?_⟩
  all_goals
    set Mk : E n → Matrix (Fin n) (Fin n) ℝ := fun x => toMat (fderiv ℝ (uS u F k) x)
    set M : E n → Matrix (Fin n) (Fin n) ℝ := fun x => toMat (fderiv ℝ u x)
    have hMk : ∀ i j, Measurable fun x => Mk x i j := measurable_toMat_fderiv _
    have hM : ∀ i j, Measurable fun x => M x i j := measurable_toMat_fderiv _
  · -- the symmetric part grows by at most the error
    calc ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (msym (Mk x)))
        ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, (ENNReal.ofReal (mfrob (msym (M x))) +
            ENNReal.ofReal (mfrob (Mk x - M x))) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_add (mfrob_nonneg _) (mfrob_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : Mk x = M x + (Mk x - M x) := by abel
          calc mfrob (msym (Mk x)) = mfrob (msym (M x) + msym (Mk x - M x)) := by
                rw [← msym_add, ← e]
            _ ≤ mfrob (msym (M x)) + mfrob (msym (Mk x - M x)) := mfrob_add_le _ _
            _ ≤ _ := by gcongr; exact mfrob_msym_le_mfrob _
      _ = (∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (msym (M x)))) + errS u F k := by
          refine lintegral_add_left' ?_ _
          refine (ENNReal.measurable_ofReal.comp (measurable_mfrob fun i j => ?_)).aemeasurable
          simp only [msym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
            smul_eq_mul]
          exact ((hM i j).add (hM j i)).const_mul _
      _ ≤ ENNReal.ofReal 3 + ENNReal.ofReal (1 / 2) := add_le_add hs hk.le
      _ = ENNReal.ofReal (7 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  · -- the distance to `A` shrinks by at most the error
    have hskew : ENNReal.ofReal N ≤
        (∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (Mk x - A))) +
          ENNReal.ofReal (1 / 2) := by
      calc ENNReal.ofReal N
          ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (M x - A)) := hA A
        _ ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, (ENNReal.ofReal (mfrob (Mk x - A)) +
              ENNReal.ofReal (mfrob (Mk x - M x))) := by
            refine lintegral_mono fun x => ?_
            rw [← ENNReal.ofReal_add (mfrob_nonneg _) (mfrob_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have e : M x - A = (Mk x - A) - (Mk x - M x) := by abel
            rw [e]
            exact mfrob_sub_le _ _
        _ = (∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (Mk x - A))) + errS u F k := by
            refine lintegral_add_left' ?_ _
            exact (ENNReal.measurable_ofReal.comp (measurable_mfrob fun i j =>
              (hMk i j).sub_const _)).aemeasurable
        _ ≤ _ := by gcongr
    rw [← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by norm_num)] at hskew
    exact hskew

/-- **Korn's inequality fails in `L¹`, smooth version**: for `n ≥ 2` and every `C` there is a
smooth map `u : ℝⁿ → ℝⁿ` with `C ∫_Q |sym Du| < ∫_Q |Du - A|` for every matrix `A`,
`Q = (0,1)ⁿ`. -/
theorem exists_smooth_korn_L1_counterexample {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ∃ u : E n → E n, ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C * ∫⁻ x in box (0 : Fin n → ℝ) 1,
          ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x)))) <
        ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ u x) - A)) := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨u, hu, hs, hA⟩ := exists_smooth_korn_L1_bounds hn (4 * C' + 1)
  refine ⟨u, hu, fun A => ?_⟩
  calc ENNReal.ofReal C * ∫⁻ x in box (0 : Fin n → ℝ) 1,
          ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x))))
      ≤ ENNReal.ofReal C' * ENNReal.ofReal (7 / 2) := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (C' * (7 / 2)) := by rw [← ENNReal.ofReal_mul hC']
    _ < ENNReal.ofReal (4 * C' + 1 - 1 / 2) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
    _ ≤ _ := hA A

end Rigidity.Laminate
