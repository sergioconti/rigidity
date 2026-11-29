/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.DeGiorgi.SobolevSpace
import Sobolev.ChartCoordinates

/-!
# Thickness averages of Sobolev functions

For `y` on the cylinder `cylinder Ω' a b = Ω' × (a, b) ⊆ ℝ^{m+1}` (last coordinate vertical), the
thickness average `thicknessAvg a b y x' = (b - a)⁻¹ ∫_a^b y (x', t) dt` satisfies
* `eLpNorm_thicknessAvg_le`: `‖ȳ‖_{L^p(Ω')} ≤ (b - a)^{-1/p} ‖y‖_{L^p(Ω' × (a,b))}` (Jensen and
  Fubini), and `memLp_thicknessAvg`;
* `hasWeakPartialDeriv_thicknessAvg`: if `∂ᵢ y = g` weakly for a horizontal direction `i`, then
  `∂ᵢ ȳ = ḡ` weakly on `Ω'` (test with `φ(x') χₙ(t)`, `χₙ → 1` on `(a, b)`, dominated
  convergence);
* `memW1p_thicknessAvg`: `y ∈ W^{1,p}(Ω' × (a,b))` implies `ȳ ∈ W^{1,p}(Ω')`.

The splitting `ℝ^m × ℝ ≃ ℝ^{m+1}` is `cylEquiv`, built from `splitEquiv` of
`Sobolev.ChartCoordinates`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Sobolev

open DeGiorgi

section cyl

variable {m : ℕ}

/-- The point of `ℝ^{m+1}` with horizontal coordinates `x'` and last coordinate `t`. -/
def cylPt (x' : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  pt t (WithLp.ofLp x')

/-- The projection of `ℝ^{m+1}` onto the first `m` coordinates. -/
def projInit : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (Fin.castSucc j))

@[simp] lemma projInit_apply (z : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    projInit z j = z (Fin.castSucc j) := rfl

@[simp] lemma cylPt_castSucc (x' : EuclideanSpace ℝ (Fin m)) (t : ℝ) (j : Fin m) :
    cylPt x' t (Fin.castSucc j) = x' j := by simp [cylPt]

@[simp] lemma cylPt_last (x' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    cylPt x' t (Fin.last m) = t := by simp [cylPt]

@[simp] lemma projInit_cylPt (x' : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projInit (cylPt x' t) = x' := by ext j; simp

lemma cylPt_projInit (z : EuclideanSpace ℝ (Fin (m + 1))) :
    cylPt (projInit z) (z (Fin.last m)) = z := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

lemma continuous_cylPt :
    Continuous fun q : EuclideanSpace ℝ (Fin m) × ℝ => cylPt q.1 q.2 := by
  unfold cylPt pt
  exact (PiLp.continuous_toLp 2 _).comp
    (Continuous.finInsertNth (A := fun _ => ℝ) (Fin.last m) continuous_snd
      ((PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).comp continuous_fst))

/-- The splitting `ℝ^m × ℝ ≃ ℝ^{m+1}` as a measurable equivalence. -/
def cylEquiv : EuclideanSpace ℝ (Fin m) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
    (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodComm).trans (splitEquiv (m := m)).symm

@[simp] lemma cylEquiv_apply (q : EuclideanSpace ℝ (Fin m) × ℝ) :
    cylEquiv q = cylPt q.1 q.2 := by
  simp [cylEquiv, splitEquiv_symm_apply, cylPt]
  rfl

lemma cylEquiv_measurePreserving :
    MeasurePreserving (cylEquiv (m := m)) volume volume := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  exact (h1.trans Measure.measurePreserving_swap).trans splitEquiv_measurePreserving.symm

/-- The cylinder `Ω' × (a, b) ⊆ ℝ^{m+1}`. -/
def cylinder (Ω' : Set (EuclideanSpace ℝ (Fin m))) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z | projInit z ∈ Ω' ∧ z (Fin.last m) ∈ Ioo a b}

@[simp] lemma cylPt_mem_cylinder {Ω' : Set (EuclideanSpace ℝ (Fin m))} {a b : ℝ}
    {x' : EuclideanSpace ℝ (Fin m)} {t : ℝ} :
    cylPt x' t ∈ cylinder Ω' a b ↔ x' ∈ Ω' ∧ t ∈ Ioo a b := by
  simp [cylinder]

lemma isOpen_cylinder {Ω' : Set (EuclideanSpace ℝ (Fin m))} (hΩ' : IsOpen Ω') (a b : ℝ) :
    IsOpen (cylinder Ω' a b) :=
  (hΩ'.preimage projInit.continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (Fin.last m) : _ →L[ℝ] ℝ).continuous)

lemma preimage_cylEquiv_cylinder (Ω' : Set (EuclideanSpace ℝ (Fin m))) (a b : ℝ) :
    cylEquiv ⁻¹' cylinder Ω' a b = Ω' ×ˢ Ioo a b := by
  ext q; simp

/-- Fubini splitting of the cylinder measure. -/
lemma measurePreserving_cylEquiv_restrict (Ω' : Set (EuclideanSpace ℝ (Fin m))) (a b : ℝ) :
    MeasurePreserving (cylEquiv (m := m))
      ((volume.restrict Ω').prod (volume.restrict (Ioo a b)))
      (volume.restrict (cylinder Ω' a b)) := by
  have h := cylEquiv_measurePreserving.restrict_preimage_emb
    (cylEquiv (m := m)).measurableEmbedding (cylinder Ω' a b)
  rw [preimage_cylEquiv_cylinder] at h
  rw [Measure.prod_restrict]
  exact h

/-- The thickness average `x' ↦ (b - a)⁻¹ ∫_a^b y (x', t) dt`. -/
def thicknessAvg (a b : ℝ) (y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    EuclideanSpace ℝ (Fin m) → ℝ :=
  fun x' => (b - a)⁻¹ * ∫ t in Ioo a b, y (cylPt x' t)

lemma aestronglyMeasurable_thicknessAvg {Ω' : Set (EuclideanSpace ℝ (Fin m))} {a b : ℝ}
    {y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hy : AEStronglyMeasurable y (volume.restrict (cylinder Ω' a b))) :
    AEStronglyMeasurable (thicknessAvg a b y) (volume.restrict Ω') := by
  have h := (hy.comp_measurePreserving
    (measurePreserving_cylEquiv_restrict Ω' a b)).integral_prod_right'
  simp only [Function.comp_def, cylEquiv_apply] at h
  exact h.const_mul _

end cyl

/-- Jensen's inequality for the average over `(a, b)`. -/
lemma enorm_average_rpow_le {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b))) :
    ‖(b - a)⁻¹ * ∫ t in Ioo a b, f t‖ₑ ^ p ≤
      ENNReal.ofReal (b - a)⁻¹ * ∫⁻ t in Ioo a b, ‖f t‖ₑ ^ p := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set ν : Measure ℝ := ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Ioo a b) with hν
  have : IsProbabilityMeasure ν := by
    constructor
    rw [hν, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hba.le), inv_mul_cancel₀ hba.ne', ENNReal.ofReal_one]
  have hfν : AEStronglyMeasurable f ν := hf.smul_measure _
  have h1 : (b - a)⁻¹ * ∫ t in Ioo a b, f t = ∫ t, f t ∂ν := by
    rw [hν, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hba.le), smul_eq_mul]
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  calc ‖(b - a)⁻¹ * ∫ t in Ioo a b, f t‖ₑ ^ p ≤ (eLpNorm f (ENNReal.ofReal p) ν) ^ p := by
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [h1]
        refine (eNorm_integral_le_lintegral_eNorm f).trans ?_
        rw [← eLpNorm_one_eq_lintegral_eNorm hfν]
        exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 hp)
    _ = ∫⁻ t, ‖f t‖ₑ ^ p ∂ν := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hfν,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one]
    _ = _ := by rw [hν, lintegral_smul_measure, smul_eq_mul]

section norm

variable {m : ℕ} {Ω' : Set (EuclideanSpace ℝ (Fin m))} {a b p : ℝ}
  {y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

/-- `∫_{Ω'} |ȳ|^p ≤ (b - a)⁻¹ ∫_{Ω' × (a,b)} |y|^p`. -/
theorem lintegral_thicknessAvg_rpow_le (hab : a < b) (hp : 1 ≤ p)
    (hy : AEStronglyMeasurable y (volume.restrict (cylinder Ω' a b))) :
    ∫⁻ x' in Ω', ‖thicknessAvg a b y x'‖ₑ ^ p ≤
      ENNReal.ofReal (b - a)⁻¹ * ∫⁻ z in cylinder Ω' a b, ‖y z‖ₑ ^ p := by
  have hmp := measurePreserving_cylEquiv_restrict Ω' a b
  have hY := hy.comp_measurePreserving hmp
  have hae := hY.prodMk_left
  have hmeas : AEMeasurable (fun q => ‖(y ∘ cylEquiv) q‖ₑ ^ p)
      ((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := hY.eNorm.pow_const p
  calc ∫⁻ x' in Ω', ‖thicknessAvg a b y x'‖ₑ ^ p
      ≤ ∫⁻ x' in Ω', ENNReal.ofReal (b - a)⁻¹ * ∫⁻ t in Ioo a b, ‖y (cylPt x' t)‖ₑ ^ p := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x' hx'
        simp only [Function.comp_def, cylEquiv_apply] at hx'
        exact enorm_average_rpow_le hab hp hx'
    _ = ENNReal.ofReal (b - a)⁻¹ * ∫⁻ x' in Ω', ∫⁻ t in Ioo a b, ‖y (cylPt x' t)‖ₑ ^ p :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (b - a)⁻¹ * ∫⁻ q, ‖(y ∘ cylEquiv) q‖ₑ ^ p
          ∂((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := by
        rw [lintegral_prod _ hmeas]
        simp
    _ = _ := by
        rw [← hmp.lintegral_comp_emb (cylEquiv (m := m)).measurableEmbedding]
        rfl

/-- `‖ȳ‖_{L^p(Ω')} ≤ (b - a)^{-1/p} ‖y‖_{L^p(Ω' × (a,b))}`. -/
theorem eLpNorm_thicknessAvg_le (hab : a < b) (hp : 1 ≤ p)
    (hy : AEStronglyMeasurable y (volume.restrict (cylinder Ω' a b))) :
    eLpNorm (thicknessAvg a b y) (ENNReal.ofReal p) (volume.restrict Ω') ≤
      ENNReal.ofReal ((b - a) ^ (-1 / p)) *
        eLpNorm y (ENNReal.ofReal p) (volume.restrict (cylinder Ω' a b)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
      (aestronglyMeasurable_thicknessAvg hy),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hy,
    ENNReal.toReal_ofReal hp0.le]
  have hc : ENNReal.ofReal ((b - a) ^ (-1 / p)) = ENNReal.ofReal (b - a)⁻¹ ^ (1 / p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hba.le) (one_div_nonneg.2 hp0.le),
      Real.inv_rpow hba.le, ← Real.rpow_neg hba.le, neg_div]
  rw [hc, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le)]
  exact ENNReal.rpow_le_rpow (lintegral_thicknessAvg_rpow_le hab hp hy)
    (one_div_nonneg.2 hp0.le)

/-- The thickness average of an `L^p` function is in `L^p`. -/
theorem memLp_thicknessAvg (hab : a < b) (hp : 1 ≤ p)
    (hy : MemLp y (ENNReal.ofReal p) (volume.restrict (cylinder Ω' a b))) :
    MemLp (thicknessAvg a b y) (ENNReal.ofReal p) (volume.restrict Ω') :=
  (eLpNorm_thicknessAvg_le hab hp hy.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy.eLpNorm_lt_top)

end norm

section weak

/-- `f * c` is integrable if `f ∈ L^p`, `p ≥ 1`, and `c` is bounded and vanishes off a set of
finite measure. -/
lemma integrable_mul_of_memLp_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f c : α → ℝ} (hf : MemLp f p μ) {S : Set α} (hμS : μ S ≠ ∞)
    (hc : AEStronglyMeasurable c μ) {C : ℝ} (hC : ∀ x, ‖c x‖ ≤ C) (hcS : ∀ x ∉ S, c x = 0) :
    Integrable (fun x => f x * c x) μ := by
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμS.lt_top⟩
  have hfS : Integrable f (μ.restrict S) := (hf.restrict S).integrable hp
  have h : IntegrableOn (fun x => f x * c x) S μ :=
    hfS.mul_bdd hc.restrict (ae_of_all _ hC)
  exact h.integrable_of_forall_notMem_eq_zero (fun x hx => by simp [hcS x hx])

/-- Smooth cut-offs `χₙ ∈ C_c^∞((a, b))`, `0 ≤ χₙ ≤ 1`, converging to `1` on `(a, b)`. -/
lemma exists_bump_seq_Ioo {a b : ℝ} (hab : a < b) :
    ∃ χ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧ (∀ n, HasCompactSupport (χ n)) ∧
      (∀ n, tsupport (χ n) ⊆ Ioo a b) ∧ (∀ n t, 0 ≤ χ n t ∧ χ n t ≤ 1) ∧
      ∀ t ∈ Ioo a b, Tendsto (fun n => χ n t) atTop (𝓝 1) := by
  set c : ℝ := (a + b) / 2
  set R : ℝ := (b - a) / 2
  have hR : 0 < R := by simp only [R]; linarith
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ0 : ∀ n, 0 < δ n := fun n => by simp only [δ]; positivity
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => by
    simp only [δ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let f : ∀ n, ContDiffBump c := fun n =>
    { rIn := R * (1 - δ n / 2)
      rOut := R * (1 - δ n / 4)
      rIn_pos := by nlinarith [hδ1 n]
      rIn_lt_rOut := by nlinarith [hδ0 n] }
  refine ⟨fun n => f n, fun n => (f n).contDiff, fun n => (f n).hasCompactSupport,
    fun n => ?_, fun n t => ⟨(f n).nonneg, (f n).le_one⟩, fun t ht => ?_⟩
  · rw [(f n).tsupport_eq, Real.closedBall_eq_Icc]
    refine Icc_subset_Ioo ?_ ?_ <;> simp only [f, c, R] <;> nlinarith [hδ0 n]
  · have hlim : Tendsto (fun n => R * (1 - δ n / 2)) atTop (𝓝 R) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)).const_mul R
      simpa [δ] using this
    have hdist : dist t c < R := by
      rw [Real.dist_eq, abs_lt]; simp only [c, R]; constructor <;> linarith [ht.1, ht.2]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually_const_lt hdist] with n hn
    exact ((f n).one_of_mem_closedBall (Metric.mem_closedBall.2 hn.le)).symm

variable {m : ℕ}

lemma projInit_single (i : Fin m) :
    projInit (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) = EuclideanSpace.single i 1 := by
  ext j; simp [Fin.castSucc_inj]

/-- The horizontal derivative of `z ↦ χ(z_{m+1}) φ(z')`. -/
lemma fderiv_bump_mul_apply {φ : EuclideanSpace ℝ (Fin m) → ℝ} {χ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (i : Fin m) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) => χ (z (Fin.last m)) * φ (projInit z)) z
        (EuclideanSpace.single (Fin.castSucc i) 1) =
      χ (z (Fin.last m)) * fderiv ℝ φ (projInit z) (EuclideanSpace.single i 1) := by
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) => z (Fin.last m))
      (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hχ _).hasFDerivAt.comp z hL
  have h2 := (hφ _).hasFDerivAt.comp z projInit.hasFDerivAt
  have h3 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) => χ (z (Fin.last m)) * φ (projInit z)) _ z :=
    h1.mul h2
  rw [h3.fderiv]
  simp [projInit_single, (Fin.castSucc_lt_last i).ne]

/-- The product test function `z ↦ χ(z_{m+1}) φ(z')` is admissible on the cylinder. -/
lemma bump_mul_admissible {Ω' : Set (EuclideanSpace ℝ (Fin m))} {a b : ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {χ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω')
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ioo a b) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) => χ (z (Fin.last m)) * φ (projInit z)) ∧
      HasCompactSupport
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) => χ (z (Fin.last m)) * φ (projInit z)) ∧
      tsupport (fun z : EuclideanSpace ℝ (Fin (m + 1)) => χ (z (Fin.last m)) * φ (projInit z))
        ⊆ cylinder Ω' a b := by
  set K : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (fun q : EuclideanSpace ℝ (Fin m) × ℝ => cylPt q.1 q.2) '' (tsupport φ ×ˢ tsupport χ)
  have hK : IsCompact K := (hφc.isCompact.prod hχc.isCompact).image continuous_cylPt
  have hsupp : ∀ z, z ∉ K → χ (z (Fin.last m)) * φ (projInit z) = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    exact hz ⟨(projInit z, z (Fin.last m)), ⟨subset_tsupport _ h2, subset_tsupport _ h1⟩,
      cylPt_projInit z⟩
  refine ⟨(hχ.comp (EuclideanSpace.proj (Fin.last m) :
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff).mul (hφ.comp projInit.contDiff),
    HasCompactSupport.intro hK hsupp, ?_⟩
  refine (closure_minimal (fun z hz => ?_) hK.isClosed).trans ?_
  · by_contra h; exact hz (hsupp z h)
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact cylPt_mem_cylinder.2 ⟨hφs hq1, hχs hq2⟩

variable {Ω' : Set (EuclideanSpace ℝ (Fin m))} {a b : ℝ}

lemma integrable_mul_comp_fst {p : ℝ≥0∞} (hp : 1 ≤ p) {Y : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hY : MemLp Y p ((volume.restrict Ω').prod (volume.restrict (Ioo a b))))
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Continuous u) (hus : HasCompactSupport u) :
    Integrable (fun q => Y q * u q.1) ((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := by
  obtain ⟨C, hC⟩ := hu.bounded_above_of_compact_support hus
  refine integrable_mul_of_memLp_of_bdd hp hY (S := tsupport u ×ˢ univ) ?_
    (hu.comp continuous_fst).aestronglyMeasurable (fun q => hC q.1)
    (fun q hq => image_eq_zero_of_notMem_tsupport (fun h => hq ⟨h, trivial⟩))
  rw [Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ((Measure.restrict_apply_le _ _).trans_lt
    hus.isCompact.measure_lt_top).ne ENNReal.ofReal_ne_top

lemma tendsto_integral_mul_bump (hΩ' : MeasurableSet Ω') {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Y : EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hY : MemLp Y p ((volume.restrict Ω').prod (volume.restrict (Ioo a b))))
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : Continuous u) (hus : HasCompactSupport u)
    {χ : ℕ → ℝ → ℝ} (hχc : ∀ n, Continuous (χ n)) (hχb : ∀ n t, 0 ≤ χ n t ∧ χ n t ≤ 1)
    (hχ : ∀ t ∈ Ioo a b, Tendsto (fun n => χ n t) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ q, Y q * (χ n q.2 * u q.1)
        ∂((volume.restrict Ω').prod (volume.restrict (Ioo a b)))) atTop
      (𝓝 (∫ q, Y q * u q.1 ∂((volume.restrict Ω').prod (volume.restrict (Ioo a b))))) := by
  have hint := integrable_mul_comp_fst hp hY hu hus
  refine tendsto_integral_of_dominated_convergence (fun q => ‖Y q * u q.1‖) (fun n => ?_)
    hint.norm (fun n => ae_of_all _ fun q => ?_) ?_
  · exact hY.aestronglyMeasurable.mul
      (((hχc n).comp continuous_snd).mul (hu.comp continuous_fst)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hχb n q.2).1]
    exact (hχb n q.2).2
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hΩ'.prod measurableSet_Ioo)] with q hq
    simpa using ((hχ q.2 hq.2).mul_const (u q.1)).const_mul (Y q)

lemma integral_thicknessAvg_mul {y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hint : Integrable (fun q => y (cylPt q.1 q.2) * u q.1)
      ((volume.restrict Ω').prod (volume.restrict (Ioo a b)))) :
    ∫ x' in Ω', thicknessAvg a b y x' * u x' =
      (b - a)⁻¹ * ∫ q, y (cylPt q.1 q.2) * u q.1
        ∂((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := by
  rw [integral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  simp only [thicknessAvg, integral_mul_const]
  ring

/-- Horizontal weak derivatives commute with the thickness average:
`∂ᵢ ȳ = (∂ᵢ y)‾` on `Ω'`. -/
theorem hasWeakPartialDeriv_thicknessAvg [NeZero m] (hΩ' : IsOpen Ω') (hab : a < b) {p : ℝ}
    (hp : 1 ≤ p) {i : Fin m} {y g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hy : MemLp y (ENNReal.ofReal p) (volume.restrict (cylinder Ω' a b)))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (cylinder Ω' a b)))
    (hyg : HasWeakPartialDeriv (Fin.castSucc i) g y (cylinder Ω' a b)) :
    HasWeakPartialDeriv i (thicknessAvg a b g) (thicknessAvg a b y) Ω' := by
  intro φ hφ hφc hφs
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hmp := measurePreserving_cylEquiv_restrict Ω' a b
  have hY : MemLp (fun q : EuclideanSpace ℝ (Fin m) × ℝ => y (cylPt q.1 q.2)) (ENNReal.ofReal p)
      ((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := by
    simpa [Function.comp_def] using hy.comp_measurePreserving hmp
  have hG : MemLp (fun q : EuclideanSpace ℝ (Fin m) × ℝ => g (cylPt q.1 q.2)) (ENNReal.ofReal p)
      ((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := by
    simpa [Function.comp_def] using hg.comp_measurePreserving hmp
  set u : EuclideanSpace ℝ (Fin m) → ℝ := fun x' => fderiv ℝ φ x' (EuclideanSpace.single i 1)
    with hu_def
  have hu : Continuous u := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hus : HasCompactSupport u := hφc.fderiv_apply (𝕜 := ℝ) _
  obtain ⟨χ, hχ, hχc, hχs, hχb, hχlim⟩ := exists_bump_seq_Ioo hab
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have heq : ∀ n, ∫ q, y (cylPt q.1 q.2) * (χ n q.2 * u q.1)
        ∂((volume.restrict Ω').prod (volume.restrict (Ioo a b))) =
      -∫ q, g (cylPt q.1 q.2) * (χ n q.2 * φ q.1)
        ∂((volume.restrict Ω').prod (volume.restrict (Ioo a b))) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := bump_mul_admissible hφ hφc hφs (hχ n) (hχc n) (hχs n)
    have h := hyg _ h1 h2 h3
    rw [← hmp.integral_comp', ← hmp.integral_comp'] at h
    simpa [fderiv_bump_mul_apply hφd ((hχ n).differentiable (by simp)), hu_def] using h
  have hL := tendsto_integral_mul_bump hΩ'.measurableSet hp' hY hu hus
    (fun n => (hχ n).continuous) hχb hχlim
  have hR := tendsto_integral_mul_bump hΩ'.measurableSet hp' hG hφ.continuous hφc
    (fun n => (hχ n).continuous) hχb hχlim
  have hlim := tendsto_nhds_unique hL (by simp_rw [heq]; exact hR.neg)
  rw [integral_thicknessAvg_mul (integrable_mul_comp_fst hp' hY hu hus),
    integral_thicknessAvg_mul (integrable_mul_comp_fst hp' hG hφ.continuous hφc), hlim, mul_neg]

/-- The thickness average of a `W^{1,p}` function on `Ω' × (a, b)` is in `W^{1,p}(Ω')`; its weak
partials are the thickness averages of the horizontal weak partials. -/
theorem memW1p_thicknessAvg [NeZero m] (hΩ' : IsOpen Ω') (hab : a < b) {p : ℝ} (hp : 1 ≤ p)
    {y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hy : MemW1p (ENNReal.ofReal p) y (cylinder Ω' a b)) :
    MemW1p (ENNReal.ofReal p) (thicknessAvg a b y) Ω' := by
  refine ⟨memLp_thicknessAvg hab hp hy.1, fun i => ?_⟩
  obtain ⟨g, hg, hyg⟩ := hy.2 (Fin.castSucc i)
  exact ⟨thicknessAvg a b g, memLp_thicknessAvg hab hp hg,
    hasWeakPartialDeriv_thicknessAvg hΩ' hab hp hy.1 hg hyg⟩

end weak

end Sobolev
