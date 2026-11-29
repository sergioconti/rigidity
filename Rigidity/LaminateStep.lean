/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.LaminateBox

/-!
# Laminates, step 2: one lamination step on a box (Lemma 4.2 of the notes)

Let `R = box lo hi`, `u_*(x) = F x + c` and `A = F + (1-θ) a ⊗ e_k`, `B = F - θ a ⊗ e_k`, so that
`F = θ A + (1-θ) B` and `A - B = a ⊗ e_k` (`rankOne a k x = x_k • a`). For `j > 0` let
`v(x) = u_*(x) + min (saw θ (j x_k) / j, dist(x, Rᶜ)) • a`, where `saw θ` is the `1`-periodic
sawtooth with slopes `1-θ` and `-θ` (`saw`). Then (`exists_lamination_step`):

* `v` is `(‖F‖ + ‖a‖)`-Lipschitz and `v = u_*` outside `R`;
* there are finitely many pairwise disjoint boxes in `R` (strips of width `θ/j`, resp. `(1-θ)/j`,
  in direction `k`, shrunk by `1/j` in the other directions) on which `v` is affine with linear
  part `A`, resp. `B`;
* for `j` large their total volume is between `(θ - ε)|R|` and `θ|R|`, resp. between
  `(1-θ-ε)|R|` and `(1-θ)|R|`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace Rigidity.Laminate

variable {n : ℕ}

/-! ### The rank-one map and the sawtooth -/

/-- The rank-one map `a ⊗ e_k : x ↦ x_k • a`. -/
def rankOne (a : E n) (k : Fin n) : E n →L[ℝ] E n :=
  (EuclideanSpace.proj k : E n →L[ℝ] ℝ).smulRight a

@[simp] lemma rankOne_apply (a : E n) (k : Fin n) (x : E n) : rankOne a k x = x k • a := rfl

/-- One tooth of the sawtooth, vertex at `m`. -/
def sawV (θ t : ℝ) (m : ℤ) : ℝ := max ((1 - θ) * (t - m)) (θ * (m - t))

/-- The `1`-periodic sawtooth: `0` at the integers, slope `1-θ` on `(m, m+θ)` and `-θ` on
`(m+θ, m+1)`. -/
def saw (θ t : ℝ) : ℝ := ⨅ m : ℤ, sawV θ t m

section Saw

variable {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
include hθ0 hθ1

lemma sawV_nonneg (t : ℝ) (m : ℤ) : 0 ≤ sawV θ t m := by
  rcases le_total (m : ℝ) t with h | h
  · exact le_max_of_le_left (mul_nonneg (by linarith) (by linarith))
  · exact le_max_of_le_right (mul_nonneg hθ0 (by linarith))

lemma bddBelow_sawV (t : ℝ) : BddBelow (range (sawV θ t)) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact sawV_nonneg hθ0 hθ1 t m⟩

lemma saw_nonneg (t : ℝ) : 0 ≤ saw θ t := le_ciInf fun m => sawV_nonneg hθ0 hθ1 t m

lemma sawV_le_add (s t : ℝ) (m : ℤ) : sawV θ s m ≤ sawV θ t m + |s - t| := by
  have h1 := le_abs_self (s - t)
  have h2 := neg_abs_le (s - t)
  refine max_le ?_ ?_
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    nlinarith
  · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    nlinarith

lemma lipschitzWith_saw : LipschitzWith 1 (saw θ) := by
  refine LipschitzWith.of_le_add_mul 1 fun s t => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have : saw θ s - |s - t| ≤ saw θ t := le_ciInf fun m => by
    have := (ciInf_le (bddBelow_sawV hθ0 hθ1 s) m).trans (sawV_le_add hθ0 hθ1 s t m)
    simp only [saw] at this ⊢
    linarith
  linarith

/-- On `[m, m + θ]` the sawtooth is `(1 - θ)(t - m)`. -/
lemma saw_eq_left {t : ℝ} {m : ℤ} (h1 : (m : ℝ) ≤ t) (h2 : t ≤ m + θ) :
    saw θ t = (1 - θ) * (t - m) := by
  refine le_antisymm ((ciInf_le (bddBelow_sawV hθ0 hθ1 t) m).trans_eq ?_) (le_ciInf fun m' => ?_)
  · exact max_eq_left (by nlinarith)
  · rcases le_or_gt m' m with h | h
    · have : (m' : ℝ) ≤ m := Int.cast_le.2 h
      exact le_max_of_le_left (by nlinarith)
    · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast Int.add_one_le_iff.2 h
      exact le_max_of_le_right (by nlinarith)

/-- On `[m + θ, m + 1]` the sawtooth is `θ (m + 1 - t)`. -/
lemma saw_eq_right {t : ℝ} {m : ℤ} (h1 : m + θ ≤ t) (h2 : t ≤ m + 1) :
    saw θ t = θ * (m + 1 - t) := by
  refine le_antisymm ((ciInf_le (bddBelow_sawV hθ0 hθ1 t) (m + 1)).trans_eq ?_)
    (le_ciInf fun m' => ?_)
  · simp only [sawV]
    push_cast
    have e1 := mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 h2)
    have e2 := mul_nonneg hθ0 (sub_nonneg.2 h2)
    exact max_eq_right (by nlinarith)
  · rcases le_or_gt m' m with h | h
    · have : (m' : ℝ) ≤ m := Int.cast_le.2 h
      exact le_max_of_le_left (by nlinarith)
    · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast Int.add_one_le_iff.2 h
      exact le_max_of_le_right (by nlinarith)

end Saw

/-! ### The function of one lamination step -/

/-- `v(x) = F x + c + min (saw θ (j x_k) / j, dist(x, Rᶜ)) • a`, `R = box lo hi`. -/
def stepFun (F : E n →L[ℝ] E n) (c a : E n) (k : Fin n) (θ j : ℝ) (lo hi : Fin n → ℝ)
    (x : E n) : E n :=
  F x + c + min (saw θ (j * x k) / j) (infDist x (box lo hi)ᶜ) • a

variable {F : E n →L[ℝ] E n} {c a : E n} {k : Fin n} {θ j : ℝ} {lo hi : Fin n → ℝ}

lemma lipschitzWith_stepFun (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hj : 0 < j) :
    LipschitzWith (‖F‖₊ + ‖a‖₊) (stepFun F c a k θ j lo hi) := by
  -- the scalar factor is `1`-Lipschitz
  have h1 : LipschitzWith 1 fun x : E n => saw θ (j * x k) / j := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hj,
      div_le_iff₀ hj]
    have := (lipschitzWith_saw hθ0 hθ1).dist_le_mul (j * x k) (j * y k)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos hj] at this
    have h2 : |x k - y k| ≤ dist x y := by rw [dist_eq_norm]; exact abs_apply_sub_le x y k
    nlinarith
  have hg : LipschitzWith 1 fun x : E n =>
      min (saw θ (j * x k) / j) (infDist x (box lo hi)ᶜ) := by
    simpa using h1.min (lipschitz_infDist_pt _)
  have hga : LipschitzWith ‖a‖₊ fun x : E n =>
      min (saw θ (j * x k) / j) (infDist x (box lo hi)ᶜ) • a := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, mul_comm]
    gcongr
    simpa [Real.dist_eq] using hg.dist_le_mul x y
  have hF : LipschitzWith ‖F‖₊ fun x : E n => F x + c := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_add_right]
    exact F.lipschitzWith.dist_le_mul x y
  exact hF.add hga

lemma stepFun_of_notMem (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hj : 0 < j) {x : E n}
    (hx : x ∉ box lo hi) : stepFun F c a k θ j lo hi x = F x + c := by
  have h0 : min (saw θ (j * x k) / j) (infDist x (box lo hi)ᶜ) = 0 := by
    rw [infDist_compl_box_eq_zero hx]
    exact min_eq_right (div_nonneg (saw_nonneg hθ0 hθ1 _) hj.le)
  simp [stepFun, h0]

/-! ### The good boxes -/

/-- Lower corners of the good boxes: `m/j` (for `A`, `b = true`) resp. `(m+θ)/j` (for `B`) in
direction `k`, `lo i + 1/j` otherwise. -/
def goodLo (θ j : ℝ) (lo : Fin n → ℝ) (k : Fin n) (b : Bool) (m : ℤ) : Fin n → ℝ :=
  Function.update (fun i => lo i + 1 / j) k (if b then m / j else (m + θ) / j)

/-- Upper corners of the good boxes: `(m+θ)/j` resp. `(m+1)/j` in direction `k`,
`hi i - 1/j` otherwise. -/
def goodHi (θ j : ℝ) (hi : Fin n → ℝ) (k : Fin n) (b : Bool) (m : ℤ) : Fin n → ℝ :=
  Function.update (fun i => hi i - 1 / j) k (if b then (m + θ) / j else (m + 1) / j)

/-- The linear parts: `A = F + (1-θ) a ⊗ e_k` (`b = true`), `B = F - θ a ⊗ e_k`. -/
def stepLin (F : E n →L[ℝ] E n) (a : E n) (k : Fin n) (θ : ℝ) (b : Bool) : E n →L[ℝ] E n :=
  if b then F + (1 - θ) • rankOne a k else F - θ • rankOne a k

/-- The weights: `θ` for `A`, `1 - θ` for `B`. -/
def stepW (θ : ℝ) (b : Bool) : ℝ := if b then θ else 1 - θ

/-- The constants of the affine maps on the good boxes. -/
def goodC (c a : E n) (θ j : ℝ) (b : Bool) (m : ℤ) : E n :=
  if b then c - ((1 - θ) * (m / j)) • a else c + (θ * ((m + 1) / j)) • a

/-- The index range: strips `[m/j, (m+1)/j] ⊆ [lo_k + 1/j, hi_k - 1/j]`. -/
def goodS (j : ℝ) (lo hi : Fin n → ℝ) (k : Fin n) : Finset ℤ :=
  Finset.Icc (⌈j * lo k⌉ + 1) (⌊j * hi k⌋ - 2)

lemma goodS_bounds (hj : 0 < j) {m : ℤ} (hm : m ∈ goodS j lo hi k) :
    lo k + 1 / j ≤ m / j ∧ (m + 1) / j ≤ hi k - 1 / j := by
  simp only [goodS, Finset.mem_Icc] at hm
  have h1 : j * lo k + 1 ≤ m := by
    have := Int.le_ceil (j * lo k)
    have : ((⌈j * lo k⌉ + 1 : ℤ) : ℝ) ≤ m := Int.cast_le.2 hm.1
    push_cast at this
    linarith
  have h2 : (m : ℝ) ≤ j * hi k - 2 := by
    have := Int.floor_le (j * hi k)
    have : (m : ℝ) ≤ ((⌊j * hi k⌋ - 2 : ℤ) : ℝ) := Int.cast_le.2 hm.2
    push_cast at this
    linarith
  constructor
  · rw [le_div_iff₀ hj, add_mul, one_div, inv_mul_cancel₀ hj.ne']
    linarith [mul_comm j (lo k)]
  · rw [div_le_iff₀ hj, sub_mul, one_div, inv_mul_cancel₀ hj.ne']
    linarith [mul_comm j (hi k)]

lemma goodLo_apply_self (b : Bool) (m : ℤ) :
    goodLo θ j lo k b m k = if b then m / j else (m + θ) / j := by
  simp [goodLo]

lemma goodHi_apply_self (b : Bool) (m : ℤ) :
    goodHi θ j hi k b m k = if b then (m + θ) / j else (m + 1) / j := by
  simp [goodHi]

lemma goodLo_apply_of_ne (b : Bool) (m : ℤ) {i : Fin n} (hi : i ≠ k) :
    goodLo θ j lo k b m i = lo i + 1 / j := by
  simp [goodLo, Function.update_of_ne hi]

lemma goodHi_apply_of_ne (b : Bool) (m : ℤ) {i : Fin n} (hik : i ≠ k) :
    goodHi θ j hi k b m i = hi i - 1 / j := by
  simp [goodHi, Function.update_of_ne hik]

/-- In direction `k` the good box `(b, m)` lies in `[m/j, (m+1)/j]`. -/
lemma goodLo_hi_self_bounds (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hj : 0 < j) (b : Bool) (m : ℤ) :
    (m : ℝ) / j ≤ goodLo θ j lo k b m k ∧ goodHi θ j hi k b m k ≤ (m + 1) / j := by
  rw [goodLo_apply_self, goodHi_apply_self]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by gcongr; linarith, le_rfl⟩
  · simp only [↓reduceIte]
    exact ⟨le_rfl, by gcongr⟩

/-- On the good boxes the step function is affine with linear part `stepLin`. -/
lemma stepFun_eq_on_good [NeZero n] (hθ0 : 0 < θ) (hθ1 : θ < 1) (hj : 0 < j) {b : Bool}
    {m : ℤ} (hm : m ∈ goodS j lo hi k) {x : E n}
    (hx : x ∈ box (goodLo θ j lo k b m) (goodHi θ j hi k b m)) :
    stepFun F c a k θ j lo hi x = stepLin F a k θ b x + goodC c a θ j b m := by
  obtain ⟨hmlo, hmhi⟩ := goodS_bounds hj hm
  have hxk := hx k
  rw [goodLo_apply_self, goodHi_apply_self] at hxk
  -- `x` lies in the box shrunk by `1/j`, so the cutoff is at least `1/j`
  have hshr : ∀ i, lo i + 1 / j ≤ x i ∧ x i ≤ hi i - 1 / j := by
    intro i
    by_cases hik : i = k
    · subst hik
      have hb := goodLo_hi_self_bounds (lo := lo) (hi := hi) (k := i) hθ0.le hθ1.le hj b m
      have hxb := hx i
      exact ⟨by linarith [hxb.1], by linarith [hxb.2]⟩
    · have hxi := hx i
      rw [goodLo_apply_of_ne b m hik, goodHi_apply_of_ne b m hik] at hxi
      exact ⟨hxi.1.le, hxi.2.le⟩
  have hcut : 1 / j ≤ infDist x (box lo hi)ᶜ := le_infDist_compl_box hshr
  have hjx : ∀ s : ℝ, s / j < x k ↔ s < j * x k := fun s => by
    rw [div_lt_iff₀ hj, mul_comm]
  have hjx' : ∀ s : ℝ, x k < s / j ↔ j * x k < s := fun s => by
    rw [lt_div_iff₀ hj, mul_comm]
  cases b
  · -- `B`: `saw = θ (m + 1 - j x_k)`
    simp only [Bool.false_eq_true, ↓reduceIte] at hxk
    have hs := saw_eq_right hθ0.le hθ1.le ((hjx _).1 hxk.1).le ((hjx' _).1 hxk.2).le
    have hmin : min (saw θ (j * x k) / j) (infDist x (box lo hi)ᶜ) = saw θ (j * x k) / j := by
      refine min_eq_left (le_trans ?_ hcut)
      rw [hs, div_le_div_iff_of_pos_right hj]
      nlinarith [(hjx _).1 hxk.1, (hjx' _).1 hxk.2]
    have : θ * (m + 1 - j * x k) / j = θ * ((m + 1) / j) - θ * x k := by
      field_simp
    simp only [stepFun, stepLin, goodC, Bool.false_eq_true, ↓reduceIte]
    rw [hmin, hs, this]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, rankOne_apply]
    module
  · -- `A`: `saw = (1 - θ)(j x_k - m)`
    simp only [↓reduceIte] at hxk
    have hs := saw_eq_left hθ0.le hθ1.le ((hjx _).1 hxk.1).le ((hjx' _).1 hxk.2).le
    have hmin : min (saw θ (j * x k) / j) (infDist x (box lo hi)ᶜ) = saw θ (j * x k) / j := by
      refine min_eq_left (le_trans ?_ hcut)
      rw [hs, div_le_div_iff_of_pos_right hj]
      nlinarith [(hjx _).1 hxk.1, (hjx' _).1 hxk.2]
    have : (1 - θ) * (j * x k - m) / j = (1 - θ) * x k - (1 - θ) * (m / j) := by
      field_simp
    simp only [stepFun, stepLin, goodC, ↓reduceIte]
    rw [hmin, hs, this]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, rankOne_apply]
    module

/-! ### Volumes and disjointness of the good boxes -/

lemma volume_goodBox (hj : 0 < j) (b : Bool) (m : ℤ) :
    volume (box (goodLo θ j lo k b m) (goodHi θ j hi k b m)) =
      ENNReal.ofReal (stepW θ b / j) *
        ∏ i ∈ Finset.univ.erase k, ENNReal.ofReal (hi i - lo i - 2 / j) := by
  classical
  rw [volume_box, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [goodLo_apply_self, goodHi_apply_self]
    congr 1
    cases b <;> simp only [stepW, Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring
  · refine Finset.prod_congr rfl fun i hi' => ?_
    rw [goodLo_apply_of_ne _ _ (Finset.ne_of_mem_erase hi'),
      goodHi_apply_of_ne _ _ (Finset.ne_of_mem_erase hi')]
    congr 1
    ring

lemma volume_box_eq_mul_prod_erase (lo hi : Fin n → ℝ) (k : Fin n) :
    volume (box lo hi) = ENNReal.ofReal (hi k - lo k) *
      ∏ i ∈ Finset.univ.erase k, ENNReal.ofReal (hi i - lo i) := by
  classical
  rw [volume_box]
  exact (Finset.mul_prod_erase _ (fun i => ENNReal.ofReal (hi i - lo i)) (Finset.mem_univ k)).symm

lemma card_goodS (j : ℝ) (lo hi : Fin n → ℝ) (k : Fin n) :
    ((goodS j lo hi k).card : ℝ) = max ((⌊j * hi k⌋ : ℝ) - ⌈j * lo k⌉ - 2) 0 := by
  rw [goodS, Int.card_Icc]
  have : ((((⌊j * hi k⌋ - 2 + 1 - (⌈j * lo k⌉ + 1)).toNat : ℕ) : ℤ) : ℝ) =
      max ((⌊j * hi k⌋ : ℝ) - ⌈j * lo k⌉ - 2) 0 := by
    rw [Int.toNat_eq_max]
    push_cast
    ring_nf
  rw [← this]
  norm_cast

lemma card_goodS_le (hj : 0 < j) (hk : lo k < hi k) :
    ((goodS j lo hi k).card : ℝ) ≤ j * (hi k - lo k) := by
  rw [card_goodS]
  have h1 := Int.floor_le (j * hi k)
  have h2 := Int.le_ceil (j * lo k)
  refine max_le (by nlinarith) (by nlinarith)

lemma le_card_goodS (j : ℝ) (lo hi : Fin n → ℝ) (k : Fin n) :
    j * (hi k - lo k) - 4 ≤ ((goodS j lo hi k).card : ℝ) := by
  rw [card_goodS]
  have h1 := Int.lt_floor_add_one (j * hi k)
  have h2 := Int.ceil_lt_add_one (j * lo k)
  exact le_max_of_le_left (by nlinarith)

lemma disjoint_goodBox (hθ0 : 0 < θ) (hθ1 : θ < 1) (hj : 0 < j) (S : Finset ℤ) :
    ((Finset.univ ×ˢ S : Finset (Bool × ℤ)) : Set (Bool × ℤ)).PairwiseDisjoint
      (fun p => box (goodLo θ j lo k p.1 p.2) (goodHi θ j hi k p.1 p.2)) := by
  rintro ⟨b, m⟩ - ⟨b', m'⟩ - hne
  simp only [Function.onFun]
  have hb := fun b m => goodLo_hi_self_bounds (lo := lo) (hi := hi) (k := k) hθ0.le hθ1.le hj b m
  have hdiv : ∀ m m' : ℤ, m < m' → ((m : ℝ) + 1) / j ≤ m' / j := fun m m' h => by
    have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast Int.add_one_le_iff.2 h
    gcongr
  rcases lt_trichotomy m m' with h | rfl | h
  · exact disjoint_box_of_le k (((hb b m).2.trans (hdiv m m' h)).trans (hb b' m').1)
  · have hbb : b ≠ b' := fun h => hne (by rw [h])
    have hmid : goodHi θ j hi k true m k = goodLo θ j lo k false m k := by
      rw [goodHi_apply_self, goodLo_apply_self]
      simp
    cases b <;> cases b'
    · exact absurd rfl hbb
    · exact (disjoint_box_of_le k hmid.le).symm
    · exact disjoint_box_of_le k hmid.le
    · exact absurd rfl hbb
  · exact (disjoint_box_of_le k (((hb b' m').2.trans (hdiv m' m h)).trans (hb b m).1)).symm

/-! ### The lamination step -/

/-- **One lamination step** (Lemma 4.2 of the notes, on a box, normal `e_k`). For
`u_*(x) = F x + c`, `A = F + (1-θ) a ⊗ e_k`, `B = F - θ a ⊗ e_k` (`stepLin F a k θ true/false`)
and `ε > 0` there are a `(‖F‖ + ‖a‖)`-Lipschitz `v` with `v = u_*` off `R = box lo hi`, and
finitely many pairwise disjoint boxes `box (blo b m) (bhi b m) ⊆ R`, `b ∈ Bool`, `m ∈ S`, on which
`v` is affine with linear part `stepLin F a k θ b`; for each `b` their total volume lies between
`(w - ε)|R|` and `w |R|`, `w = stepW θ b` (`θ` resp. `1 - θ`). -/
theorem exists_lamination_step [NeZero n] (F : E n →L[ℝ] E n) (c a : E n) (k : Fin n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {lo hi : Fin n → ℝ} (hlh : ∀ i, lo i < hi i) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (v : E n → E n) (S : Finset ℤ) (blo bhi : Bool → ℤ → Fin n → ℝ) (bc : Bool → ℤ → E n),
      LipschitzWith (‖F‖₊ + ‖a‖₊) v ∧
      (∀ x ∉ box lo hi, v x = F x + c) ∧
      (∀ b, ∀ m ∈ S, ∀ i, blo b m i < bhi b m i) ∧
      (∀ b, ∀ m ∈ S, box (blo b m) (bhi b m) ⊆ box lo hi) ∧
      (∀ b, ∀ m ∈ S, ∀ x ∈ box (blo b m) (bhi b m), v x = stepLin F a k θ b x + bc b m) ∧
      ((Finset.univ ×ˢ S : Finset (Bool × ℤ)) : Set (Bool × ℤ)).PairwiseDisjoint
        (fun p => box (blo p.1 p.2) (bhi p.1 p.2)) ∧
      (∀ b, ENNReal.ofReal (stepW θ b - ε) * volume (box lo hi) ≤
        ∑ m ∈ S, volume (box (blo b m) (bhi b m))) ∧
      (∀ b, ∑ m ∈ S, volume (box (blo b m) (bhi b m)) ≤
        ENNReal.ofReal (stepW θ b) * volume (box lo hi)) := by
  classical
  set len : Fin n → ℝ := fun i => hi i - lo i with hlen_def
  have hlen : ∀ i, 0 < len i := fun i => sub_pos.2 (hlh i)
  set P : ℝ := ∏ i, len i
  have hP : 0 < P := Finset.prod_pos fun i _ => hlen i
  have hw : ∀ b, 0 < stepW θ b := fun b => by
    cases b <;> simp only [stepW, Bool.false_eq_true, ↓reduceIte] <;> linarith
  -- the main term of the lower bound and its limit
  set L : Bool → ℕ → ℝ := fun b j => (len k - 4 / j) * stepW θ b *
    ∏ i ∈ Finset.univ.erase k, (len i - 2 / j)
  have hLlim : ∀ b, Tendsto (L b) atTop (𝓝 (stepW θ b * P)) := by
    intro b
    have h0 : ∀ C : ℝ, Tendsto (fun j : ℕ => C / (j : ℝ)) atTop (𝓝 0) :=
      fun C => tendsto_const_div_atTop_nhds_zero_nat C
    have hlim : Tendsto (L b) atTop (𝓝 ((len k - 0) * stepW θ b *
        ∏ i ∈ Finset.univ.erase k, (len i - 0))) :=
      ((tendsto_const_nhds.sub (h0 4)).mul tendsto_const_nhds).mul
        (tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (h0 2))
    convert hlim using 2
    simp only [sub_zero, P]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    ring
  have hev : ∀ᶠ j : ℕ in atTop, 0 < (j : ℝ) ∧ (∀ i, 2 / (j : ℝ) < len i) ∧
      ∀ b, (stepW θ b - ε) * P < L b j := by
    refine (eventually_gt_atTop 0).mono (fun j hj => (Nat.cast_pos.2 hj)) |>.and
      ((eventually_all.2 fun i => (tendsto_const_div_atTop_nhds_zero_nat 2).eventually
        (gt_mem_nhds (hlen i))).and
      (eventually_all.2 fun b => (hLlim b).eventually (lt_mem_nhds ?_)))
    nlinarith [hw b]
  obtain ⟨j, hj, hj2, hjL⟩ := hev.exists
  set jr : ℝ := (j : ℝ) with hjr
  -- the volumes
  have hQ : ∏ i ∈ Finset.univ.erase k, ENNReal.ofReal (hi i - lo i - 2 / jr) =
      ENNReal.ofReal (∏ i ∈ Finset.univ.erase k, (len i - 2 / jr)) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ => (sub_pos.2 (hj2 i)).le).symm
  have hQ0 : 0 ≤ ∏ i ∈ Finset.univ.erase k, (len i - 2 / jr) :=
    Finset.prod_nonneg fun i _ => (sub_pos.2 (hj2 i)).le
  have hsum : ∀ b, ∑ m ∈ goodS jr lo hi k,
      volume (box (goodLo θ jr lo k b m) (goodHi θ jr hi k b m))
      = ENNReal.ofReal ((goodS jr lo hi k).card * (stepW θ b / jr) *
          ∏ i ∈ Finset.univ.erase k, (len i - 2 / jr)) := by
    intro b
    have hwj : 0 ≤ stepW θ b / jr := div_nonneg (hw b).le hj.le
    simp only [volume_goodBox hj, Finset.sum_const, nsmul_eq_mul, hQ]
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hwj),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hR : volume (box lo hi) = ENNReal.ofReal P := by
    rw [volume_box, ENNReal.ofReal_prod_of_nonneg fun i _ => (hlen i).le]
  have hcard := le_card_goodS jr lo hi k
  have hcard' := card_goodS_le hj (hlh k)
  refine ⟨stepFun F c a k θ jr lo hi, goodS jr lo hi k, goodLo θ jr lo k, goodHi θ jr hi k,
    goodC c a θ jr, lipschitzWith_stepFun hθ0.le hθ1.le hj,
    fun x hx => stepFun_of_notMem hθ0.le hθ1.le hj hx, ?_, ?_,
    fun b m hm x hx => stepFun_eq_on_good hθ0 hθ1 hj hm hx, disjoint_goodBox hθ0 hθ1 hj _, ?_, ?_⟩
  · -- the good boxes are nondegenerate
    intro b m _ i
    by_cases hik : i = k
    · subst hik
      rw [goodLo_apply_self, goodHi_apply_self]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        gcongr
      · simp only [↓reduceIte]
        gcongr
        linarith
    · rw [goodLo_apply_of_ne b m hik, goodHi_apply_of_ne b m hik]
      have := hj2 i
      simp only [len] at this
      have h2 : 1 / jr + 1 / jr = 2 / jr := by ring
      linarith
  · -- the good boxes lie in `R`
    intro b m hm
    obtain ⟨hmlo, hmhi⟩ := goodS_bounds hj hm
    have hb := goodLo_hi_self_bounds (lo := lo) (hi := hi) (k := k) hθ0.le hθ1.le hj b m
    have hj1 : 0 < 1 / jr := by positivity
    refine box_subset_box (fun i => ?_) (fun i => ?_)
    · by_cases hik : i = k
      · subst hik; linarith [hb.1]
      · rw [goodLo_apply_of_ne b m hik]; linarith
    · by_cases hik : i = k
      · subst hik; linarith [hb.2]
      · rw [goodHi_apply_of_ne b m hik]; linarith
  · intro b
    rw [hsum, hR, ← ENNReal.ofReal_mul' hP.le]
    refine ENNReal.ofReal_le_ofReal ((hjL b).le.trans ?_)
    simp only [L]
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have hwb := hw b
    have : (len k - 4 / jr) * stepW θ b = stepW θ b / jr * (jr * len k - 4) := by
      field_simp
    rw [this, mul_comm (((goodS jr lo hi k).card : ℝ))]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  · intro b
    rw [hsum, hR, ← ENNReal.ofReal_mul (hw b).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hP' : P = len k * ∏ i ∈ Finset.univ.erase k, len i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hprod : ∏ i ∈ Finset.univ.erase k, (len i - 2 / jr) ≤ ∏ i ∈ Finset.univ.erase k, len i :=
      Finset.prod_le_prod₀ (fun i _ => (sub_pos.2 (hj2 i)).le) fun i _ => by
        have : 0 < 2 / jr := by positivity
        linarith
    rw [hP']
    have hwb := hw b
    calc ((goodS jr lo hi k).card : ℝ) * (stepW θ b / jr) *
          ∏ i ∈ Finset.univ.erase k, (len i - 2 / jr)
        ≤ (jr * len k) * (stepW θ b / jr) * ∏ i ∈ Finset.univ.erase k, len i := by
          have hwj : 0 ≤ stepW θ b / jr := div_nonneg hwb.le hj.le
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard' hwj) hQ0).trans
            (mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hj.le (hlen k).le) hwj))
      _ = stepW θ b * (len k * ∏ i ∈ Finset.univ.erase k, len i) := by
          field_simp

end Rigidity.Laminate
