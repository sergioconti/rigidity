/-
Copyright (c) 2026 Sergio Conti, Scott Armstrong, Julia Kempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Scott Armstrong, Julia Kempe
-/
import Sobolev.DeGiorgi.SobolevPoincare
import Sobolev.DeGiorgi.UnitBallApproximationCore.Rescaling

/-!
# Affine change of variables and Poincare on arbitrary balls

* `HasWeakPartialDeriv.comp_affine`, `HasWeakGrad.comp_affine`: if `u` has weak gradient `G`
  on `Ω`, then `y ↦ u (x₀ + r • y)` has weak gradient `r • G (x₀ + r • y)` on
  `{y | x₀ + r • y ∈ Ω}`.
* `eLpNorm_comp_affine`: `L^p` norm scaling.
* `poincare_ball_W1p`: Poincare inequality on `B(x₀, r)` with constant `C_poinc_val d * r`.

Provenance: contains code adapted from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE`), file
`DeGiorgi/UnitBallApproximationCore/Rescaling.lean`: `HasWeakPartialDeriv.comp_affine` (from the
private `weakPartialDeriv_rescale_to_unitBall`, generalized from balls to arbitrary sets),
`affMap_measurableEmbedding`, `affMap_map_volume`, `MemLp.comp_affMap` (from
`rescale_memLp_helper`), `eLpNorm_comp_affine` (from `eLpNorm_rescale_to_unitBall`),
`MemW1pWitness.comp_affine` (from `MemW1pWitness.rescale_to_unitBall`). The other declarations
are new.

Apart from the adapted code listed above, the code was written by Claude Opus 5.5 and
Claude Sonnet 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal

namespace Sobolev

open DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The affine map `y ↦ x₀ + r • y`. -/
def affMap (x₀ : E) (r : ℝ) : E → E := fun y => x₀ + r • y

omit [NeZero d] in
lemma affMap_measurableEmbedding {x₀ : E} {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding (affMap x₀ r) :=
  ((MeasurableEquiv.addLeft x₀).measurableEmbedding).comp
    ((Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv.measurableEmbedding)

omit [NeZero d] in
lemma affMap_map_volume {x₀ : E} {r : ℝ} (hr : 0 < r) :
    Measure.map (affMap x₀ r) (volume : Measure E) =
      ENNReal.ofReal (|r ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) := by
  rw [show affMap x₀ r = (fun z => x₀ + z) ∘ (fun z => r • z) from rfl,
    ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr.ne',
    Measure.map_smul _ (measurable_const_add x₀).aemeasurable,
    (measurePreserving_add_left volume x₀).map_eq, abs_inv]

omit [NeZero d] in
lemma affMap_preimage_ball {x₀ : E} {r : ℝ} (hr : 0 < r) :
    affMap x₀ r ⁻¹' Metric.ball x₀ r = Metric.ball (0 : E) 1 := by
  ext z
  simp only [affMap, mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
  rw [show x₀ + r • z - x₀ = r • z by abel, norm_smul, Real.norm_of_nonneg hr.le]
  constructor <;> intro h <;> nlinarith

omit [NeZero d] in
/-- Change of variables for integrals over the preimage of a set. -/
lemma setIntegral_comp_affMap {x₀ : E} {r : ℝ} (hr : 0 < r) (Ω : Set E) (f : E → ℝ) :
    ∫ y in affMap x₀ r ⁻¹' Ω, f (affMap x₀ r y) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ x in Ω, f x := by
  have hT := affMap_measurableEmbedding (d := d) (x₀ := x₀) hr
  rw [← hT.setIntegral_map, affMap_map_volume hr, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos hr _)]
  rfl

omit [NeZero d] in
/-- `MemLp` pulled back along the affine map. -/
lemma MemLp.comp_affMap {p : ℝ≥0∞} {x₀ : E} {r : ℝ} (hr : 0 < r) {Ω : Set E} {f : E → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (fun z => f (x₀ + r • z)) p (volume.restrict (affMap x₀ r ⁻¹' Ω)) := by
  have hT := affMap_measurableEmbedding (d := d) (x₀ := x₀) hr
  change MemLp (f ∘ affMap x₀ r) p _
  rw [← hT.memLp_map_measure_iff, ← hT.restrict_map, affMap_map_volume hr,
    Measure.restrict_smul]
  exact hf.smul_measure ENNReal.ofReal_ne_top

omit [NeZero d] in
/-- `L^p` norm scaling under `y ↦ x₀ + r • y`. -/
theorem eLpNorm_comp_affine {p : ℝ≥0∞} {x₀ : E} {r : ℝ} {f : E → ℝ} (Ω : Set E)
    (hr : 0 < r) (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    eLpNorm (fun z => f (x₀ + r • z)) p (volume.restrict (affMap x₀ r ⁻¹' Ω)) =
      ENNReal.ofReal (r⁻¹ ^ (d / p.toReal)) * eLpNorm f p (volume.restrict Ω) := by
  have hT := affMap_measurableEmbedding (d := d) (x₀ := x₀) hr
  change eLpNorm (f ∘ affMap x₀ r) p _ = _
  rw [← hT.eLpNorm_map_measure, ← hT.restrict_map, affMap_map_volume hr,
    Measure.restrict_smul, eLpNorm_smul_measure_of_ne_zero_of_ne_top hp hp']
  simp only [smul_eq_mul]
  congr 1
  have hfin : Module.finrank ℝ E = d := by simp
  rw [hfin, abs_of_pos (pow_pos hr d), show (r ^ d)⁻¹ = r⁻¹ ^ d from (inv_pow r d).symm]
  have hn : (0 : ℝ) ≤ r⁻¹ := inv_nonneg.mpr hr.le
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hn d) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast (r⁻¹) d, ← Real.rpow_mul hn]
  congr 2
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  ring

omit [NeZero d] in
/-- Affine change of variables for a weak partial derivative. -/
theorem HasWeakPartialDeriv.comp_affine {i : Fin d} {x₀ : E} {r : ℝ} {u g : E → ℝ} {Ω : Set E}
    (hr : 0 < r) (h : HasWeakPartialDeriv i g u Ω) :
    HasWeakPartialDeriv i (fun z => r * g (x₀ + r • z)) (fun z => u (x₀ + r • z))
      (affMap x₀ r ⁻¹' Ω) := by
  intro φ hφ_smooth hφ_supp hφ_sub
  set ψ : E → ℝ := fun x => φ (r⁻¹ • (x - x₀))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ_smooth.comp ((contDiff_const_smul r⁻¹).comp (contDiff_id.sub contDiff_const))
  have hψ_supp : HasCompactSupport ψ := by
    set h : E ≃ₜ E := (Homeomorph.addRight (-x₀)).trans
      (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    exact (show ψ = φ ∘ h from by
      ext x
      simp [ψ, h, Homeomorph.addRight, Homeomorph.smulOfNeZero, sub_eq_add_neg]) ▸
      hφ_supp.comp_homeomorph h
  have hψ_tsub : tsupport ψ ⊆ Ω := by
    intro x hx
    have hcont : Continuous (fun x : E => r⁻¹ • (x - x₀)) :=
      (continuous_const_smul r⁻¹).comp (continuous_id.sub continuous_const)
    have h2 := hφ_sub ((tsupport_comp_subset_preimage _ hcont) hx)
    simpa [affMap, smul_smul, mul_inv_cancel₀ hr.ne'] using h2
  have key := h ψ hψ_smooth hψ_supp hψ_tsub
  have hψ_at_T : ∀ z : E, ψ (x₀ + r • z) = φ z := fun z => by
    change φ (r⁻¹ • ((x₀ + r • z) - x₀)) = φ z
    simp [smul_smul, inv_mul_cancel₀ hr.ne']
  have hfderiv_rel : ∀ z : E, (fderiv ℝ φ z) (EuclideanSpace.single i 1) =
      r * (fderiv ℝ ψ (x₀ + r • z)) (EuclideanSpace.single i 1) := by
    intro z
    set S := fun x : E => r⁻¹ • (x - x₀)
    have harg : S (x₀ + r • z) = z := by
      simp [S, smul_smul, inv_mul_cancel₀ hr.ne']
    have hS_fd : HasFDerivAt S (r⁻¹ • ContinuousLinearMap.id ℝ E) (x₀ + r • z) := by
      have h3 := (hasFDerivAt_id (𝕜 := ℝ) (x₀ + r • z)).sub
        (hasFDerivAt_const (𝕜 := ℝ) x₀ (x₀ + r • z))
      simp only [sub_zero] at h3
      exact h3.const_smul r⁻¹
    have hφ_at : HasFDerivAt φ (fderiv ℝ φ z) z :=
      ((hφ_smooth.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
    rw [← harg] at hφ_at
    have h_comp := hφ_at.comp (x₀ + r • z) hS_fd
    rw [harg] at h_comp
    rw [show ψ = φ ∘ S from rfl, h_comp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  set c := (r ^ Module.finrank ℝ E)⁻¹
  have lhs_eq :
      ∫ z in affMap x₀ r ⁻¹' Ω, u (x₀ + r • z) * (fderiv ℝ φ z) (EuclideanSpace.single i 1) =
        r * (c * ∫ x in Ω, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
    simp_rw [hfderiv_rel, show ∀ z : E,
      u (x₀ + r • z) * (r * (fderiv ℝ ψ (x₀ + r • z)) (EuclideanSpace.single i 1)) =
        r * (u (x₀ + r • z) * (fderiv ℝ ψ (x₀ + r • z)) (EuclideanSpace.single i 1))
      from fun z => by ring]
    rw [integral_const_mul]
    congr 1
    exact setIntegral_comp_affMap hr Ω
      (fun x => u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
  have rhs_eq :
      -∫ z in affMap x₀ r ⁻¹' Ω, r * g (x₀ + r • z) * φ z =
        -(r * (c * ∫ x in Ω, g x * ψ x)) := by
    simp_rw [show ∀ z, r * g (x₀ + r • z) * φ z =
      r * (g (x₀ + r • z) * ψ (x₀ + r • z)) from
      fun z => by rw [hψ_at_T]; ring]
    rw [integral_const_mul]
    congr 1
    congr 1
    exact setIntegral_comp_affMap hr Ω (fun x => g x * ψ x)
  rw [lhs_eq, rhs_eq, key]
  ring

omit [NeZero d] in
/-- Affine change of variables for a weak gradient. -/
theorem HasWeakGrad.comp_affine {x₀ : E} {r : ℝ} {u : E → ℝ} {G : E → E} {Ω : Set E}
    (hr : 0 < r) (h : HasWeakGrad G u Ω) :
    HasWeakGrad (fun z => r • G (x₀ + r • z)) (fun z => u (x₀ + r • z))
      (affMap x₀ r ⁻¹' Ω) := by
  intro i
  simpa [smul_eq_mul] using HasWeakPartialDeriv.comp_affine (x₀ := x₀) hr (h i)

omit [NeZero d] in
/-- Affine change of variables for `W^{1,p}` witnesses. -/
noncomputable def MemW1pWitness.comp_affine {p : ℝ≥0∞} {x₀ : E} {r : ℝ} {u : E → ℝ}
    {Ω : Set E} (hr : 0 < r) (hw : MemW1pWitness p u Ω) :
    MemW1pWitness p (fun z => u (x₀ + r • z)) (affMap x₀ r ⁻¹' Ω) where
  memLp := MemLp.comp_affMap hr hw.memLp
  weakGrad := fun z => r • hw.weakGrad (x₀ + r • z)
  weakGrad_component_memLp := by
    intro i
    simpa [smul_eq_mul] using
      (MemLp.comp_affMap (x₀ := x₀) hr (hw.weakGrad_component_memLp i)).const_mul r
  isWeakGrad := HasWeakGrad.comp_affine hr hw.isWeakGrad

omit [NeZero d] in
/-- `MemW1p` is preserved by affine change of variables. -/
theorem MemW1p.comp_affine {p : ℝ≥0∞} {x₀ : E} {r : ℝ} {u : E → ℝ} {Ω : Set E}
    (hr : 0 < r) (hu : MemW1p p u Ω) :
    MemW1p p (fun z => u (x₀ + r • z)) (affMap x₀ r ⁻¹' Ω) := by
  classical
  have hw := MemW1pWitness.comp_affine (x₀ := x₀) hr (MemW1p.someWitness hu)
  exact ⟨hw.memLp, fun i => ⟨_, hw.weakGrad_component_memLp i, hw.isWeakGrad i⟩⟩

omit [NeZero d] in
lemma average_comp_affMap_ball {x₀ : E} {r : ℝ} (hr : 0 < r) (u : E → ℝ) :
    ⨍ z in Metric.ball (0 : E) 1, u (x₀ + r • z) = ⨍ x in Metric.ball x₀ r, u x := by
  have h1 := setIntegral_comp_affMap (x₀ := x₀) hr (Metric.ball x₀ r) u
  have h2 := setIntegral_comp_affMap (x₀ := x₀) hr (Metric.ball x₀ r) (fun _ => (1 : ℝ))
  rw [affMap_preimage_ball hr] at h1 h2
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h2
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  change (volume.real (Metric.ball (0 : E) 1))⁻¹ * ∫ z in Metric.ball (0 : E) 1, u (affMap x₀ r z)
    = _
  rw [h1, h2, mul_inv, inv_inv]
  have : (r ^ Module.finrank ℝ E) ≠ 0 := (pow_pos hr _).ne'
  field_simp

/-- Poincare inequality on an arbitrary ball, `eLpNorm` form. -/
theorem poincare_ball_W1p {p : ℝ} (hp : 1 < p) {u : E → ℝ} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball x₀ r)) :
    eLpNorm (fun x => u x - ⨍ y in Metric.ball x₀ r, u y ∂volume)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) ≤
    ENNReal.ofReal (C_poinc_val d * r) *
      eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ r)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpre := affMap_preimage_ball (d := d) (x₀ := x₀) hr
  have hm : MemLp (fun z => u (x₀ + r • z)) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : E) 1)) := by
    have := MemLp.comp_affMap (x₀ := x₀) hr hw.memLp
    rwa [hpre] at this
  have hc : ∀ i : Fin d, MemLp (fun z => (r • hw.weakGrad (x₀ + r • z)) i) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : E) 1)) := fun i => by
    have := (MemLp.comp_affMap (x₀ := x₀) hr (hw.weakGrad_component_memLp i)).const_mul r
    rw [hpre] at this
    simpa [smul_eq_mul] using this
  have hg : HasWeakGrad (fun z => r • hw.weakGrad (x₀ + r • z)) (fun z => u (x₀ + r • z))
      (Metric.ball (0 : E) 1) := by
    have := HasWeakGrad.comp_affine (x₀ := x₀) hr hw.isWeakGrad
    rwa [hpre] at this
  let hw1 : MemW1pWitness (ENNReal.ofReal p) (fun z => u (x₀ + r • z)) (Metric.ball (0 : E) 1) :=
    { memLp := hm
      weakGrad := fun z => r • hw.weakGrad (x₀ + r • z)
      weakGrad_component_memLp := hc
      isWeakGrad := hg }
  have key := poincare_unitBall_W1p_public hp hw1
  have hL : (fun z => u (x₀ + r • z) - ⨍ y in Metric.ball (0 : E) 1, u (x₀ + r • y) ∂volume) =
      fun z => (fun x => u x - ⨍ y in Metric.ball x₀ r, u y ∂volume) (x₀ + r • z) := by
    funext z; simp only [average_comp_affMap_ball hr u]
  have hR : (fun z => ‖hw1.weakGrad z‖) =
      fun z => (fun x => r * ‖hw.weakGrad x‖) (x₀ + r • z) := by
    funext z
    change ‖r • hw.weakGrad (x₀ + r • z)‖ = _
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  rw [hL, hR, ← hpre, eLpNorm_comp_affine (x₀ := x₀)
    (f := fun x => u x - ⨍ y in Metric.ball x₀ r, u y ∂volume) _ hr hp0 hpt,
    eLpNorm_comp_affine (x₀ := x₀) (f := fun x => r * ‖hw.weakGrad x‖) _ hr hp0 hpt] at key
  rw [show (fun x => r * ‖hw.weakGrad x‖) = r • (fun x => ‖hw.weakGrad x‖) from rfl,
    eLpNorm_const_smul, Real.eNorm_eq_ofReal hr.le] at key
  have hne : ENNReal.ofReal (r⁻¹ ^ (d / (ENNReal.ofReal p).toReal)) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hnt : ENNReal.ofReal (r⁻¹ ^ (d / (ENNReal.ofReal p).toReal)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have key2 : ENNReal.ofReal (r⁻¹ ^ (d / (ENNReal.ofReal p).toReal)) *
      eLpNorm (fun x => u x - ⨍ y in Metric.ball x₀ r, u y ∂volume) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ r)) ≤
      ENNReal.ofReal (r⁻¹ ^ (d / (ENNReal.ofReal p).toReal)) *
        (ENNReal.ofReal (C_poinc_val d * r) *
          eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x₀ r))) := by
    refine key.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (C_poinc_val_pos (Nat.pos_of_ne_zero (NeZero.ne d))).le]
    ring
  exact (ENNReal.mul_le_mul_iff_right hne hnt).1 key2

/-- Poincare inequality on an arbitrary ball, real integral form (when `‖∇u‖ ∈ L^p`). -/
theorem poincare_ball_W1p_integral {p : ℝ} (hp : 1 < p) {u : E → ℝ} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball x₀ r))
    (hG : MemLp (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ r))) :
    ∫ x in Metric.ball x₀ r, |u x - ⨍ y in Metric.ball x₀ r, u y ∂volume| ^ p ≤
      (C_poinc_val d * r) ^ p * ∫ x in Metric.ball x₀ r, ‖hw.weakGrad x‖ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpp : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hp' : 0 < p := by linarith
  have hC : 0 ≤ C_poinc_val d * r :=
    mul_nonneg (C_poinc_val_pos (Nat.pos_of_ne_zero (NeZero.ne d))).le hr.le
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf : MemLp (fun x => u x - ⨍ y in Metric.ball x₀ r, u y ∂volume) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball x₀ r)) :=
    hw.memLp.sub (memLp_const _)
  have h := poincare_ball_W1p hp hr hw
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hpt, hG.eLpNorm_eq_integral_rpow_norm hp0 hpt,
    hpp, ← ENNReal.ofReal_mul hC] at h
  have hB : 0 ≤ ∫ x in Metric.ball x₀ r, ‖‖hw.weakGrad x‖‖ ^ p :=
    integral_nonneg fun x => by positivity
  have hA : 0 ≤ ∫ x in Metric.ball x₀ r, ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ ^ p :=
    integral_nonneg fun x => by positivity
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h2 := Real.rpow_le_rpow (by positivity) h hp'.le
  rw [Real.rpow_inv_rpow hA (by positivity), Real.mul_rpow hC (by positivity),
    Real.rpow_inv_rpow hB (by positivity)] at h2
  simpa [Real.norm_eq_abs, abs_abs] using h2

/-- Poincare on a ball, existence of a constant. -/
theorem poincare_ball_W1p_exists_const {p : ℝ} (hp : 1 < p) {u : E → ℝ} {x₀ : E} {r : ℝ}
    (hr : 0 < r) (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball x₀ r)) :
    ∃ a : ℝ, eLpNorm (fun x => u x - a) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ r)) ≤
      ENNReal.ofReal (C_poinc_val d * r) *
        eLpNorm (fun x => ‖hw.weakGrad x‖) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x₀ r)) :=
  ⟨_, poincare_ball_W1p hp hr hw⟩

end Sobolev
