/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Liouville
import Rigidity.Frobenius
import Rigidity.PiolaSplit
import Rigidity.Weyl

/-!
# Liouville's theorem for Lipschitz maps (Liouville 2)

We formalize Theorem "Liouville 2" of the lecture notes: if `Ω ⊆ ℝⁿ` is open,
`u ∈ W^{1,∞}_loc(Ω; ℝⁿ)` and `Du ∈ SO(n)` almost everywhere in `Ω`, then `D²u = 0`.

`W^{1,∞}_loc` is formulated as `LocallyLipschitzOn Ω u`, and `Du` is the classical derivative
`fderiv ℝ u`, which exists almost everywhere by Rademacher's theorem.

The proof follows the *first* proof of the notes.  Locally around a point of `Ω` we work on a ball
`B ⊆ Ω` on which `u` is Lipschitz and extend `u|_B` to a globally Lipschitz map `v`
(`LipschitzOnWith.extend_finite_dimension`).  Since rotations coincide with their cofactor matrix
(`CofDist.cof_toMat_of_isRotation`), the weak Piola identity (`Piola.weak_piola`, applied to the
weak Jacobian of `v` from `PiolaSplit.isWeakJacobian_fderiv`) gives, for each component `v_a`,
`∫_B ∇v_a · ∇φ = 0` for all `φ ∈ C_c^∞(B)`, i.e. `Δ v_a = 0` weakly.  Weyl's lemma
(`Weyl.weyl_of_energy`) then shows that `v_a` agrees a.e. on `B`, hence everywhere on `B` by
continuity, with a smooth function.  So `u` is `C^∞` on `Ω`; by continuity of `Du` and closedness of
`SO(n)`, `Du ∈ SO(n)` everywhere in `Ω` (the set where this fails is open and null), and Liouville's
theorem for `C¹` maps (`fderiv_fderiv_eq_zero_of_isRotation`,
`eventually_eq_affine_of_isRotation`) concludes.

## Main results

* `Rigidity.liouville2`: `u` is `C^∞` on `Ω`, `Du ∈ SO(n)` everywhere on `Ω`, `D²u = 0` on `Ω` and
  `u` is locally affine;
* `Rigidity.liouville2_affine`: if moreover `Ω` is (pre)connected, `u` is globally affine on `Ω`,
  `u y = u x₀ + R (y - x₀)` with the rotation `R = Du(x₀)`.

## Deviations from the notes

* `u ∈ W^{1,∞}(Ω)` is replaced by the weaker `u ∈ W^{1,∞}_loc(Ω)` (locally Lipschitz), and `Du` is
  the a.e. classical derivative (Rademacher).  Unlike in Liouville 1, `det Du = 1` is used here:
  it is needed for `cof Du = Du`.
* The conclusion is local (the notes' `D²u = 0` in `Ω`); we also record `u ∈ C^∞(Ω)`,
  `Du ∈ SO(n)` everywhere, local affinity, and global affinity on connected `Ω`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace Rigidity

namespace Liouville2

open CofDist PiolaSplit

variable {n : ℕ}

/-- Local smoothness: around every point of `Ω` there is a ball on which `u` is `C^∞`. -/
theorem exists_ball_contDiffOn [NeZero n] {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → E n}
    (hu : LocallyLipschitzOn Ω u)
    (hrot : ∀ᵐ x ∂(volume.restrict Ω), IsRotation (fderiv ℝ u x)) {x : E n} (hx : x ∈ Ω) :
    ∃ r > 0, ball x r ⊆ Ω ∧ ContDiffOn ℝ ∞ u (ball x r) := by
  obtain ⟨K, t, ht, hK⟩ := hu hx
  rw [hΩ.nhdsWithin_eq hx] at ht
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hΩ.mem_nhds hx))
  set B := ball x r with hBdef
  have hBΩ : B ⊆ Ω := fun y hy => (hrsub hy).2
  obtain ⟨v, hv, huv⟩ := (hK.mono fun y hy => (hrsub hy).1).extend_finite_dimension
  set K' := lipschitzExtensionConstant (E n) * K
  -- `Dv = Du` on `B`
  have hfd : ∀ y ∈ B, fderiv ℝ v y = fderiv ℝ u y := fun y hy =>
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (huv hz).symm)
  have hrotB : ∀ᵐ y ∂(volume.restrict B), IsRotation (fderiv ℝ v y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBΩ hrot,
      ae_restrict_mem isOpen_ball.measurableSet] with y h1 h2
    rwa [hfd y h2]
  set G : E n → Matrix (Fin n) (Fin n) ℝ := fun y => toMat (fderiv ℝ v y) with hGdef
  have hJ := isWeakJacobian_fderiv hv
  have hcofB : ∀ᵐ y ∂(volume.restrict B), Piola.cof (G y) = G y := by
    filter_upwards [hrotB] with y hy using cof_toMat_of_isRotation hy
  -- the energy identity `∫_B ∑_j G_{aj} ∂_jφ = 0` (Piola + `cof G = G`)
  have hE : ∀ a, ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      ∫ y in B, ∑ j, G y a j * fderiv ℝ φ y (EuclideanSpace.single j 1) = 0 := by
    intro a φ hφ hc hs
    have hP := Piola.weak_piola isOpen_univ hJ a hφ hc (subset_univ _)
    have hzero : ∀ y ∉ B, fderiv ℝ φ y = 0 := fun y hy => by
      have hy' : y ∉ tsupport (fderiv ℝ φ) := fun h => hy (hs (tsupport_fderiv_subset ℝ h))
      exact image_eq_zero_of_notMem_tsupport hy'
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) fun y hy => by
      simp [hzero y hy]] at hP
    rw [← hP]
    refine integral_congr_ae ?_
    filter_upwards [hcofB] with y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy]
  -- each component of `v` agrees with a smooth function on `B`
  have hcomp : ∀ a, ContDiffOn ℝ ∞ (fun y => u y a) B := by
    intro a
    have hva := lipschitzWith_component hv a
    set Gw : E n → E n := fun y => (WithLp.equiv 2 (Fin n → ℝ)).symm
      (fun i => fderiv ℝ (fun z => v z a) y (EuclideanSpace.single i 1)) with hGw
    have hgrad : DeGiorgi.HasWeakGrad Gw (fun z => v z a) B :=
      Sobolev.LipschitzWith.hasWeakGrad_fderiv hva isOpen_ball
    have hloc : ∀ i, LocallyIntegrableOn (fun y => Gw y i) B volume := by
      intro i
      refine (Measure.integrableOn_of_bounded (M := K') measure_ball_lt_top.ne
        ?_ (ae_of_all _ fun y => ?_)).locallyIntegrableOn
      · exact (Sobolev.measurable_fderiv_apply_dir _).aestronglyMeasurable
      · simpa [hGw, Real.norm_eq_abs] using Sobolev.LipschitzWith.abs_fderiv_single_le hva y i
    have hEa : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        ∫ y in B, ∑ i, Gw y i * fderiv ℝ φ y (EuclideanSpace.single i 1) = 0 := by
      intro φ hφ hc hs
      rw [← hE a φ hφ hc hs]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hv.ae_differentiableAt] with y hy
      simp [hGw, hGdef, fderiv_component_apply hy]
    obtain ⟨g, hgv, hgs, -⟩ := Weyl.weyl_of_energy isOpen_ball
      (hva.continuous.locallyIntegrable.locallyIntegrableOn _) hloc hgrad hEa
    have heq : EqOn g (fun z => v z a) B :=
      Measure.eqOn_open_of_ae_eq hgv isOpen_ball hgs.continuousOn hva.continuous.continuousOn
    exact hgs.congr fun y hy => by rw [heq hy]; simp [huv hy]
  exact ⟨r, hr, hBΩ, contDiffOn_piLp' 2 hcomp⟩

end Liouville2

variable {n : ℕ}

open Liouville2 in
/-- **Liouville's theorem for Lipschitz maps** (Theorem "Liouville 2" of the notes).  Let `Ω` be
open and `u` locally Lipschitz on `Ω` (`u ∈ W^{1,∞}_loc(Ω;ℝⁿ)`) with `Du ∈ SO(n)` a.e. in `Ω`.
Then `u` is `C^∞` on `Ω`, `Du ∈ SO(n)` everywhere in `Ω`, `D²u = 0` on `Ω`, and `u` is affine near
each point of `Ω`. -/
theorem liouville2 {Ω : Set (E n)} (hΩ : IsOpen Ω) {u : E n → E n} (hu : LocallyLipschitzOn Ω u)
    (hrot : ∀ᵐ x ∂(volume.restrict Ω), IsRotation (fderiv ℝ u x)) :
    ContDiffOn ℝ ∞ u Ω ∧ (∀ x ∈ Ω, IsRotation (fderiv ℝ u x)) ∧
      (∀ x ∈ Ω, fderiv ℝ (fderiv ℝ u) x = 0) ∧
      (∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, u y = u x + fderiv ℝ u x (y - x)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `ℝ⁰` is a point: everything is trivial
    refine ⟨contDiffOn_of_subsingleton, fun x _ => ?_, fun x _ => Subsingleton.elim _ _,
      fun x _ => Eventually.of_forall fun y => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (fderiv ℝ u x) 1]
    exact IsRotation.one
  have : NeZero n := ⟨hn⟩
  have hsmooth : ContDiffOn ℝ ∞ u Ω := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨r, hr, -, hs⟩ := exists_ball_contDiffOn hΩ hu hrot hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr, hs.mono inter_subset_right⟩
  -- `Du ∈ SO(n)` everywhere: the bad set is open and null
  have hrot' : ∀ x ∈ Ω, IsRotation (fderiv ℝ u x) := by
    have hcont : ContinuousOn (fderiv ℝ u) Ω :=
      hsmooth.continuousOn_fderiv_of_isOpen hΩ (by simp)
    have hopen : IsOpen (Ω ∩ fderiv ℝ u ⁻¹' {R | IsRotation R}ᶜ) :=
      hcont.isOpen_inter_preimage hΩ isCompact_setOf_isRotation.isClosed.isOpen_compl
    have hnull : volume (Ω ∩ fderiv ℝ u ⁻¹' {R | IsRotation R}ᶜ) = 0 := by
      rw [ae_restrict_iff' hΩ.measurableSet, ae_iff] at hrot
      refine measure_mono_null (fun y ⟨hy1, hy2⟩ => ?_) hrot
      exact fun h => hy2 (h hy1)
    have hempty := hopen.measure_eq_zero_iff volume |>.mp hnull
    intro x hx
    by_contra h
    exact (eq_empty_iff_forall_notMem.mp hempty) x ⟨hx, h⟩
  have h1 : ContDiffOn ℝ 1 u Ω := hsmooth.of_le (by simp)
  exact ⟨hsmooth, hrot', fderiv_fderiv_eq_zero_of_isRotation hΩ h1 hrot',
    eventually_eq_affine_of_isRotation hΩ h1 hrot'⟩

/-- **Liouville 2, connected case**: if in addition `Ω` is (pre)connected, then `u` is globally
affine on `Ω` with rotational gradient: `u y = u x₀ + R (y - x₀)` for all `y ∈ Ω`, where
`R = Du(x₀) ∈ SO(n)`. -/
theorem liouville2_affine {Ω : Set (E n)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {u : E n → E n}
    (hu : LocallyLipschitzOn Ω u)
    (hrot : ∀ᵐ x ∂(volume.restrict Ω), IsRotation (fderiv ℝ u x)) {x₀ : E n} (hx₀ : x₀ ∈ Ω) :
    IsRotation (fderiv ℝ u x₀) ∧ ∀ y ∈ Ω, u y = u x₀ + fderiv ℝ u x₀ (y - x₀) := by
  obtain ⟨hs, hR, hD2, -⟩ := liouville2 hΩ hu hrot
  have hdiff : DifferentiableOn ℝ u Ω := hs.differentiableOn (by simp)
  have hdiff2 : DifferentiableOn ℝ (fderiv ℝ u) Ω :=
    (hs.fderiv_of_isOpen hΩ (m := 1) (by simp)).differentiableOn (by simp)
  have hconst : ∀ y ∈ Ω, fderiv ℝ u y = fderiv ℝ u x₀ := fun y hy =>
    hΩ.is_const_of_fderiv_eq_zero hΩc hdiff2 (fun z hz => hD2 z hz) hy hx₀
  refine ⟨hR x₀ hx₀, fun y hy => ?_⟩
  set R := fderiv ℝ u x₀
  have hd' : DifferentiableOn ℝ (fun z => u z - R z) Ω :=
    hdiff.sub R.differentiable.differentiableOn
  have h0 : EqOn (fderiv ℝ (fun z => u z - R z)) 0 Ω := fun z hz => by
    rw [fderiv_fun_sub (hdiff.differentiableAt (hΩ.mem_nhds hz)) R.differentiableAt,
      hconst z hz, R.fderiv]
    simp
  have := hΩ.is_const_of_fderiv_eq_zero hΩc hd' h0 hy hx₀
  rw [map_sub]
  rw [← sub_eq_zero] at this ⊢
  rw [← this]
  abel

end Rigidity
