/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.LaminateSmooth
import Rigidity.LaminateMatrix

/-!
# Laminates: geometric rigidity fails in `L¹` (linearization)

Let `u` be the smooth map of `exists_smooth_korn_L1_bounds`, with `∫_Q |sym Du| ≤ 7/2` and
`∫_Q |Du - B| ≥ N - 1/2` for every matrix `B`, and `v(x) = x + ε u(x)`. Then `Dv = Id + ε Du`, so
`dist(Dv, SO(n)) ≤ ε |sym Du| + (√n/2) ε² |Du|²` (`distSO_one_add_smul_le`) and
`|Dv - A| = ε |Du - ε⁻¹(A - Id)|`. Since `Du` is bounded on the closed cube, for `ε` small
`C ∫_Q dist(Dv, SO(n)) < ∫_Q |Dv - A|` for every matrix `A`
(`exists_smooth_fjm_L1_counterexample`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal ContDiff

noncomputable section

namespace Rigidity.Laminate

open Rigidity.CofDist

/-- **Geometric rigidity fails in `L¹`**: for `n ≥ 2` and every `C` there is a smooth map
`v : ℝⁿ → ℝⁿ` with `C ∫_Q dist(Dv, SO(n)) < ∫_Q |Dv - A|` for every matrix `A`,
`Q = (0,1)ⁿ`. -/
theorem exists_smooth_fjm_L1_counterexample {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ∃ v : E n → E n, ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ,
      ENNReal.ofReal C * ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (distSO (fderiv ℝ v x)) <
        ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ v x) - A)) := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨u, hu, hs, hA⟩ := exists_smooth_korn_L1_bounds hn (4 * C' + 2)
  -- a bound for `|Du|` on the closed cube
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : E n) n).exists_bound_of_continuousOn
    (hu.continuous_fderiv (by simp)).continuousOn
  set G' : ℝ := √n * max G 0
  have hG' : ∀ x ∈ box (0 : Fin n → ℝ) 1, mfrob (toMat (fderiv ℝ u x)) ≤ G' := fun x hx => by
    rw [mfrob_toMat]
    refine (fnorm_le_sqrt_mul_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((hG x (box_zero_one_subset_closedBall hx)).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hG'0 : 0 ≤ G' := by positivity
  set Kc : ℝ := √n / 2 * G' ^ 2
  have hKc : 0 ≤ Kc := by positivity
  set ε : ℝ := 1 / (2 * (C' * Kc + 1))
  have hε : 0 < ε := by positivity
  have hεK : C' * Kc * ε ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hC' hKc]
  set v : E n → E n := fun x => x + ε • u x
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_id.add (hu.const_smul ε)
  have hDv : ∀ x, fderiv ℝ v x = 1 + ε • fderiv ℝ u x := fun x => by
    have hd : DifferentiableAt ℝ u x := (hu.differentiable (by simp)) x
    have h : HasFDerivAt v (ContinuousLinearMap.id ℝ (E n) + ε • fderiv ℝ u x) x :=
      (hasFDerivAt_id x).add (hd.hasFDerivAt.const_smul ε)
    rw [h.fderiv]
    rfl
  refine ⟨v, hv, fun A => ?_⟩
  -- the distance to `SO(n)`
  have hdist : ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (distSO (fderiv ℝ v x)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal (7 / 2) + ENNReal.ofReal (Kc * ε ^ 2) := by
    calc ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (distSO (fderiv ℝ v x))
        ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, (ENNReal.ofReal ε *
            ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x)))) +
              ENNReal.ofReal (Kc * ε ^ 2)) := by
          refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_box _ _)
            fun x hx => ?_)
          rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add
            (mul_nonneg hε.le (mfrob_nonneg _)) (mul_nonneg hKc (sq_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hDv]
          refine (distSO_one_add_smul_le _ hε.le).trans ?_
          have h1 := hG' x hx
          have h2 := mfrob_nonneg (toMat (fderiv ℝ u x))
          have h4 : mfrob (toMat (fderiv ℝ u x)) ^ 2 ≤ G' ^ 2 := by gcongr
          have h3 : 0 ≤ √(n : ℝ) / 2 * ε ^ 2 := by positivity
          have h5 := mul_le_mul_of_nonneg_left h4 h3
          have h6 : Kc * ε ^ 2 = √(n : ℝ) / 2 * ε ^ 2 * G' ^ 2 := by simp only [Kc]; ring
          rw [h6]
          linarith
      _ = ENNReal.ofReal ε * (∫⁻ x in box (0 : Fin n → ℝ) 1,
            ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x))))) +
          ENNReal.ofReal (Kc * ε ^ 2) * volume (box (0 : Fin n → ℝ) 1) := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (7 / 2) + ENNReal.ofReal (Kc * ε ^ 2) := by
          rw [volume_box_zero_one, mul_one]
          gcongr
  -- the distance to `A`
  have hlow : ENNReal.ofReal ε * ENNReal.ofReal (4 * C' + 2 - 1 / 2) ≤
      ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ v x) - A)) := by
    set B : Matrix (Fin n) (Fin n) ℝ := ε⁻¹ • (A - 1)
    calc ENNReal.ofReal ε * ENNReal.ofReal (4 * C' + 2 - 1 / 2)
        ≤ ENNReal.ofReal ε * ∫⁻ x in box (0 : Fin n → ℝ) 1,
            ENNReal.ofReal (mfrob (toMat (fderiv ℝ u x) - B)) := by gcongr; exact hA B
      _ = ∫⁻ x in box (0 : Fin n → ℝ) 1,
            ENNReal.ofReal ε * ENNReal.ofReal (mfrob (toMat (fderiv ℝ u x) - B)) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ v x) - A)) := by
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul hε.le, hDv, toMat_one_add_smul]
          congr 1
          have : 1 + ε • toMat (fderiv ℝ u x) - A = ε • (toMat (fderiv ℝ u x) - B) := by
            simp only [B, smul_sub, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
            abel
          rw [this, mfrob_smul, abs_of_pos hε]
  -- the comparison
  calc ENNReal.ofReal C * ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (distSO (fderiv ℝ v x))
      ≤ ENNReal.ofReal C' * (ENNReal.ofReal ε * ENNReal.ofReal (7 / 2) +
          ENNReal.ofReal (Kc * ε ^ 2)) := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (C' * (ε * (7 / 2) + Kc * ε ^ 2)) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hC']
    _ < ENNReal.ofReal (ε * (4 * C' + 2 - 1 / 2)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]
        nlinarith
    _ = ENNReal.ofReal ε * ENNReal.ofReal (4 * C' + 2 - 1 / 2) := ENNReal.ofReal_mul hε.le
    _ ≤ _ := hlow

end Rigidity.Laminate
