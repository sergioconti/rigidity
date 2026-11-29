/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.KornAffine
import Rigidity.KornLp

/-!
# Korn's inequality (Theorem 2.1), affine variant (2.2), `1 < p < ∞`

With `a(x)ⱼ = ∑ᵢ Aᵢⱼ xᵢ + bⱼ`, `A` skew:
`∫_Ω |u - a|^p ≤ C diam(Ω)^p ∫_Ω |Eu|^p` and `∫_Ω |Du - A|^p ≤ C ∫_Ω |Eu|^p`, `C = C(n, p, L, R)`.
Proof as for `p = 2` (`KornAffine.lean`): `KornProof.korn_eLpNorm` for `A`, then the Poincaré
inequality (`Sobolev.poincare_lipschitzSet_sobolev_vector`) for `u - Ax`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace Rigidity.KornProof

variable {d : ℕ}

/-- **Korn's inequality** (Theorem 2.1), `1 < p < ∞`, affine variant `(2.2)` of the notes. -/
theorem korn_affine_Lp [NeZero d] (L : ℝ≥0) (R : ℝ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (E d)), Sobolev.IsLipschitzSet L R Ω → IsPreconnected Ω →
      ∀ (u : E d → E d) (G : Fin d → Fin d → E d → ℝ),
        (∀ j, MemLp (fun x => u x j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        (∀ i j, DeGiorgi.HasWeakPartialDeriv i (G i j) (fun x => u x j) Ω) →
        (∀ i j, MemLp (G i j) (ENNReal.ofReal p) (volume.restrict Ω)) →
        ∃ (A : Fin d → Fin d → ℝ) (b : E d), (∀ i j, A j i = -A i j) ∧
          ∫ x in Ω, (∑ j, (u x j - (∑ i, A i j * x i + b j)) ^ 2) ^ (p / 2) ≤
            C * diam Ω ^ p * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) ∧
          ∫ x in Ω, (∑ i, ∑ j, (G i j x - A i j) ^ 2) ^ (p / 2) ≤
            C * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀, hK⟩ := korn_eLpNorm (d := d) L R hp
  set Wc := Sobolev.weightedPoincareConst d p (max L 1) R with hWc
  have hWc_top : Wc ≠ ⊤ := Sobolev.weightedPoincareConst_ne_top hp.le
  set K : ℝ := (d : ℝ) ^ (p - 1) * Wc.toReal * d * C₀ ^ p with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (C₀ ^ p) K, le_max_of_le_left (by positivity), ?_⟩
  intro Ω hL hconn u G hu hG hGp
  have hΩo := hL.isOpen
  have hb := hL.isBounded
  set μ := volume.restrict Ω with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set P := ENNReal.ofReal p with hPdef
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hPdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hloc : ∀ {f : E d → ℝ}, MemLp f P μ → LocallyIntegrableOn f Ω := fun hf =>
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hP1)
  obtain ⟨A, hAskew, hA⟩ := hK Ω hL hconn u G (fun j => hloc (hu j)) hG hGp
  set Sv : E d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun x => matVec fun i j => (G i j x + G j i x) / 2 with hSv
  set Bv : E d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun x => matVec fun i j => G i j x - A i j with hBv
  have hSvL : MemLp Sv P μ := memLp_matVec hP1 (memLp_sym hGp)
  have hSvm : AEStronglyMeasurable Sv μ := hSvL.aestronglyMeasurable
  have hBvm : AEStronglyMeasurable Bv μ := aestronglyMeasurable_matVec fun i j =>
    (hGp i j).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hRHS : ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) =
      (∫⁻ x in Ω, ‖Sv x‖ₑ ^ p).toReal := by
    rw [← eLpNorm_rpow_eq hSvm hp0, ← integral_norm_rpow_eq hSvm hp0]
    simp only [hSv, norm_matVec_rpow]
    rfl
  -- the gradient estimate
  have hGrad : ∫ x in Ω, (∑ i, ∑ j, (G i j x - A i j) ^ 2) ^ (p / 2) ≤
      C₀ ^ p * ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) := by
    have h := integral_rpow_le_of_eLpNorm_le hBvm hp0 hSvL hC₀ hA
    simp only [hBv, hSv, norm_matVec_rpow] at h
    exact h
  have hS0 : 0 ≤ ∫ x in Ω, (∑ i, ∑ j, ((G i j x + G j i x) / 2) ^ 2) ^ (p / 2) :=
    integral_nonneg fun x => by positivity
  -- the linear part is in `L^p(Ω)`
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hℓ : ∀ j, MemLp (fun x => linPart A j x) P μ := fun j =>
    MemLp.of_bound (linPart A j).continuous.aestronglyMeasurable (‖linPart A j‖ * r)
      ((ae_restrict_iff' hΩo.measurableSet).2 (Filter.Eventually.of_forall fun x hx =>
        ((linPart A j).le_opNorm x).trans
          (mul_le_mul_of_nonneg_left (by simpa using hr hx) (norm_nonneg _))))
  have hKp : ∀ {f : E d → ℝ}, MemLp f P μ → ∀ K, K ⊆ Ω → MemLp f P (volume.restrict K) :=
    fun hf K hKΩ => hf.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  -- `v = u - Ax` and its weak gradient `G - A`
  set v : E d → E d := fun x => WithLp.toLp 2 (fun j => u x j - linPart A j x) with hv
  set H : Fin d → E d → E d := fun j x => WithLp.toLp 2 (fun i => G i j x - A i j) with hH
  have hvL : ∀ j, MemLp (fun x => v x j) P μ := fun j => (hu j).sub (hℓ j)
  have hHL : ∀ j i, MemLp (fun x => H j x i) P μ := fun j i => (hGp i j).sub (memLp_const _)
  have hweak : ∀ j, DeGiorgi.HasWeakGrad (H j) (fun x => v x j) Ω := fun j i =>
    hasWeakPartialDeriv_sub hΩo (hG i j) (hasWeakPartialDeriv_linPart hΩo A i j) (hloc (hu j))
      (hloc (hℓ j)) (hloc (hGp i j)) (hloc (memLp_const _))
  obtain ⟨a, ha⟩ := Sobolev.poincare_lipschitzSet_sobolev_vector (ι := Fin d) hL hconn
    hp.le (u := v) (G := H) (fun K _ hKΩ j => hKp (hvL j) K hKΩ)
    (fun K _ hKΩ j i => hKp (hHL j i) K hKΩ) hweak
  refine ⟨A, a, hAskew, ?_, hGrad.trans (by gcongr; exact le_max_left _ _)⟩
  -- the columns of `G - A` are bounded by the Frobenius norm
  have hcol : ∀ j y, ‖H j y‖ ≤ ‖Bv y‖ := by
    intro j y
    rw [EuclideanSpace.norm_eq, hBv, norm_matVec]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    simp only [hH, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j' => (G i j' y - A i j') ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hBp : ∫⁻ y in Ω, ‖Bv y‖ₑ ^ p ≤ ENNReal.ofReal (C₀ ^ p) * ∫⁻ y in Ω, ‖Sv y‖ₑ ^ p := by
    have h1 := ENNReal.rpow_le_rpow hA hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hC₀ hp0.le,
      eLpNorm_rpow_eq hBvm hp0, eLpNorm_rpow_eq hSvm hp0] at h1
  have hsumH : ∑ j, ∫⁻ y in Ω, ‖H j y‖ₑ ^ p ≤
      d * (ENNReal.ofReal (C₀ ^ p) * ∫⁻ y in Ω, ‖Sv y‖ₑ ^ p) := by
    calc ∑ j, ∫⁻ y in Ω, ‖H j y‖ₑ ^ p ≤ ∑ _j : Fin d, ∫⁻ y in Ω, ‖Bv y‖ₑ ^ p :=
          Finset.sum_le_sum fun j _ => lintegral_mono fun y =>
            ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 (hcol j y)) hp0.le
      _ = d * ∫⁻ y in Ω, ‖Bv y‖ₑ ^ p := by simp
      _ ≤ _ := by gcongr
  -- the Poincaré inequality, in terms of real integrals
  have hvm : AEStronglyMeasurable (fun x => v x - a) μ := by
    have : AEStronglyMeasurable (fun x => (fun j => u x j - linPart A j x)) μ := by
      rw [aestronglyMeasurable_iff_aemeasurable]
      exact aemeasurable_pi_iff.2 fun j => (hvL j).aestronglyMeasurable.aemeasurable
    exact ((PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable this).sub
      aestronglyMeasurable_const
  have hLHS : ∫ x in Ω, (∑ j, (u x j - (∑ i, A i j * x i + a j)) ^ 2) ^ (p / 2) =
      (∫⁻ x in Ω, ‖v x - a‖ₑ ^ p).toReal := by
    rw [← eLpNorm_rpow_eq hvm hp0, ← integral_norm_rpow_eq hvm hp0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [hv, linPart_apply, Real.norm_eq_abs, sq_abs]
      ring
    · ring
  have hfin : ∫⁻ y in Ω, ‖Sv y‖ₑ ^ p ≠ ⊤ := by
    rw [← eLpNorm_rpow_eq hSvm hp0]
    exact ENNReal.rpow_ne_top_of_nonneg hp0.le hSvL.ne
  have hchain : ∫⁻ x in Ω, ‖v x - a‖ₑ ^ p ≤
      (d : ℝ≥0∞) ^ (p - 1) * Wc * ENNReal.ofReal (diam Ω) ^ p *
        (d * (ENNReal.ofReal (C₀ ^ p) * ∫⁻ y in Ω, ‖Sv y‖ₑ ^ p)) := by
    refine ha.trans ?_
    simp only [Fintype.card_fin]
    gcongr
  have hne : (d : ℝ≥0∞) ^ (p - 1) * Wc * ENNReal.ofReal (diam Ω) ^ p *
      (d * (ENNReal.ofReal (C₀ ^ p) * ∫⁻ y in Ω, ‖Sv y‖ₑ ^ p)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hWc_top) ?_)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin))
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
    · exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  rw [hLHS]
  refine (ENNReal.toReal_mono hne hchain).trans ?_
  rw [hRHS]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal diam_nonneg, ENNReal.toReal_ofReal (by positivity : 0 ≤ C₀ ^ p)]
  have hX : 0 ≤ (∫⁻ y in Ω, ‖Sv y‖ₑ ^ p).toReal := ENNReal.toReal_nonneg
  calc (d : ℝ) ^ (p - 1) * Wc.toReal * diam Ω ^ p * (d * (C₀ ^ p *
        (∫⁻ y in Ω, ‖Sv y‖ₑ ^ p).toReal))
      = K * diam Ω ^ p * (∫⁻ y in Ω, ‖Sv y‖ₑ ^ p).toReal := by rw [hKdef]; ring
    _ ≤ max (C₀ ^ p) K * diam Ω ^ p * (∫⁻ y in Ω, ‖Sv y‖ₑ ^ p).toReal := by
        gcongr; exact le_max_right _ _

end Rigidity.KornProof
