/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Cube
import Sobolev.LipschitzSet

/-!
# Cubes are uniformly Lipschitz sets

The open cubes `Rigidity.cube x r = x + (-r, r)ⁿ` are `(L, R)`-Lipschitz sets in the sense of
`Sobolev.IsLipschitzSet` (Definition 5.1 of Conti–Zwicknagl), with constants `L = n + 1` and
`R = 8n + 1` depending only on `n` (`isLipschitzSet_cube`).

Construction: the chart scale is `ε = r/4`.  At *any* point `x` (in particular at boundary
points) choose signs `s i = ±1` with `s i (x i - x₀ i) ≥ 0` and the outer diagonal direction
`ν = n^{-1/2} ∑ s i eᵢ`.  In `B_{r/4}(x)` the cube coincides with `{y | ∀ i, s i (y i - x₀ i) < r}`
(the opposite constraints are inactive there), which is the subgraph `{⟪ν,y⟫ < f y}` of
`f y = min_i (√n (r - s i (y i - x₀ i)) + ⟪ν, y⟫)`; each term is constant along `ν`, and
`f` is `(√n + 1)`-Lipschitz.

Also: `isPreconnected_cube`, `closure_cube`, `frontier_cube`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open Set Metric
open scoped NNReal

noncomputable section

namespace Rigidity

variable {n : ℕ}

lemma isPreconnected_cube (x₀ : E n) (r : ℝ) : IsPreconnected (cube x₀ r) :=
  (convex_cube x₀ r).isPreconnected

lemma closure_cube (x₀ : E n) {r : ℝ} (hr : 0 < r) : closure (cube x₀ r) = ccube x₀ r :=
  (closure_cube_subset x₀ r).antisymm (ccube_subset_closure_cube x₀ hr)

lemma frontier_cube (x₀ : E n) {r : ℝ} (hr : 0 < r) :
    frontier (cube x₀ r) = ccube x₀ r \ cube x₀ r := by
  rw [(isOpen_cube x₀ r).frontier_eq, closure_cube x₀ hr]

/-- The chart at `x` for `cube x₀ r` at scale `r/4` (valid at every point `x`). -/
lemma cube_chart [NeZero n] (x₀ x : E n) {r : ℝ} (hr : 0 < r) :
    ∃ (ν : E n) (f : E n → ℝ), ‖ν‖ = 1 ∧ LipschitzWith ((n : ℝ≥0) + 1) f ∧
      (∀ y (t : ℝ), f (y + t • ν) = f y) ∧
      ball x (r / 4) ∩ cube x₀ r = ball x (r / 4) ∩ {y | inner ℝ ν y < f y} := by
  set s : Fin n → ℝ := fun i => if x i - x₀ i < 0 then -1 else 1 with hs_def
  have hs2 : ∀ i, s i * s i = 1 := fun i => by
    simp only [hs_def]; split_ifs <;> norm_num
  have hsabs : ∀ i, |s i| = 1 := fun i => by
    simp only [hs_def]; split_ifs <;> norm_num
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set c : ℝ := Real.sqrt n with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 hn
  have hcc : c * c = n := Real.mul_self_sqrt hn.le
  set ν : E n := WithLp.toLp 2 (fun i => s i / c) with hν_def
  have hνi : ∀ i, ν i = s i / c := fun i => rfl
  have hν : ‖ν‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have : ∀ i, ‖ν i‖ ^ 2 = 1 / n := fun i => by
      rw [Real.norm_eq_abs, sq_abs, hνi, div_pow, sq, hs2, sq, hcc]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hνν : inner ℝ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  -- the affine pieces
  set g : Fin n → E n → ℝ := fun i y => c * (r - s i * (y i - x₀ i)) + inner ℝ ν y with hg_def
  set f : E n → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty (fun i => g i y) with hf_def
  refine ⟨ν, f, hν, ?_, ?_, ?_⟩
  · -- Lipschitz
    refine LipschitzWith.of_le_add_mul _ fun y z => ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => g i z)
    have hfy : f y ≤ g j y := Finset.inf'_le _ (Finset.mem_univ j)
    have hfz : f z = g j z := hj
    rw [hfz]
    refine hfy.trans ?_
    have h1 : |y j - z j| ≤ dist y z := by
      rw [dist_eq_norm]; simpa using abs_le_norm (y - z) j
    have h2 : inner ℝ ν y - inner ℝ ν z ≤ dist y z := by
      rw [← inner_sub_right, dist_eq_norm]
      refine (real_inner_le_norm _ _).trans ?_
      rw [hν, one_mul]
    have h3 : -(s j * (y j - x₀ j)) + s j * (z j - x₀ j) ≤ dist y z := by
      have : -(s j * (y j - x₀ j)) + s j * (z j - x₀ j) = - (s j * (y j - z j)) := by ring
      rw [this]
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, hsabs, one_mul]; exact h1
    have hsq : c ≤ n := by
      rw [hc_def, Real.sqrt_le_left]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
        nlinarith
      · exact hn.le
    have hd : 0 ≤ dist y z := dist_nonneg
    simp only [hg_def]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 hc.le, mul_le_mul_of_nonneg_right hsq hd]
  · -- invariance along ν
    intro y t
    simp only [hf_def]
    refine Finset.inf'_congr _ rfl fun i _ => ?_
    simp only [hg_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hνi, inner_add_right,
      inner_smul_right, hνν]
    have : s i * (y i + t * (s i / c) - x₀ i) = s i * (y i - x₀ i) + t / c := by
      field_simp
      linear_combination t * hs2 i
    rw [this]
    field_simp
    ring
  · -- the chart identity
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
    intro hy
    rw [mem_ball] at hy
    simp only [hf_def, Finset.lt_inf'_iff, Finset.mem_univ, true_implies, hg_def]
    have hyi : ∀ i, |y i - x i| < r / 4 := fun i =>
      (by rw [dist_eq_norm] at hy; exact (abs_le_norm (y - x) i).trans_lt (by simpa using hy))
    constructor
    · intro hyc i
      have h := hyc i
      have : s i * (y i - x₀ i) < r :=
        (le_abs_self _).trans_lt (by rw [abs_mul, hsabs, one_mul]; exact h)
      nlinarith
    · intro h i
      have hi := h i
      have hlt : s i * (y i - x₀ i) < r := by
        by_contra hge
        push Not at hge
        nlinarith
      have hyi' := abs_lt.1 (hyi i)
      rw [abs_lt]
      simp only [hs_def] at hlt
      split_ifs at hlt with hneg
      · constructor <;> linarith
      · push Not at hneg
        constructor <;> linarith

/-- Open cubes are uniformly Lipschitz sets: `L = n + 1`, `R = 8n + 1`, chart scale `ε = r/4`. -/
theorem isLipschitzSet_cube [NeZero n] :
    ∃ (L : ℝ≥0) (R : ℝ), ∀ (x : E n) (r : ℝ), 0 < r →
      Sobolev.IsLipschitzSet L R (cube x r) := by
  refine ⟨(n : ℝ≥0) + 1, 8 * n + 1, fun x₀ r hr => ⟨isOpen_cube x₀ r, r / 4, by positivity,
    fun y hy z hz => ?_, fun x _ => cube_chart x₀ x hr⟩⟩
  have h : dist y z ≤ n * (2 * r) := by
    rw [dist_eq_norm]
    refine norm_le_of_forall_abs_le _ (by positivity) fun i => ?_
    have h1 := abs_lt.1 (hy i)
    have h2 := abs_lt.1 (hz i)
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end Rigidity
