/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.LaminateTree
import Rigidity.LaminateMatrix

/-!
# Laminates, step 4: Korn's inequality fails in `L¹` (Section 4 of the notes)

* Integrals of `φ(Dv)` over the box for a realization of a laminate `T`
  (`IsRealization.pieceSum_le_lintegral`, `IsRealization.lintegral_le`):
  `∑ |U| φ(G) ≤ ∫_R φ(Dv) ≤ |R| T.avg φ + K ε |R|` if `φ ≤ K` on `‖X‖ ≤ M`.
* The laminate of the notes in the plane `A_{x,y} = x P + y Q`, `P = e_p⊗e_q + e_q⊗e_p`,
  `Q = e_p⊗e_q - e_q⊗e_p`, `p ≠ q` (entries `(p,q) = x + y`, `(q,p) = x - y`): `lamT J s` splits
  `A_{s,0}` into `A_{0,s}` (weight `1/3`), `A_{0,-2s}` (weight `1/6`) and `lamT (J-1) (2s)`
  (weight `1/2`). Its averages: `∫ (F₁₂ - F₂₁)_± = 2Js/3` and `∫ |sym F| ≤ 2s`.
* `exists_korn_L1_counterexample`: for `n ≥ 2` and every `C` there is a Lipschitz
  `u : ℝⁿ → ℝⁿ`, linear off the unit cube `Q`, with `C ∫_Q |sym Du| < ∫_Q |Du - A|` for **every**
  matrix `A` (Frobenius norms). For `c = A₁₂ - A₂₁` one has `|Du - A| ≥ |g - c|/2`,
  `g = (Du)₁₂ - (Du)₂₁`, and `∫ |g - c| ≥ min (∫ g₊) (∫ g₋)`, which removes the dependence
  on `A`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace Rigidity.Laminate

open Rigidity.CofDist

variable {n : ℕ}

/-! ### Integrals over a realization -/

/-- The union of the pieces. -/
def pieceUnion : List (Set (E n) × (E n →L[ℝ] E n)) → Set (E n)
  | [] => ∅
  | p :: L => p.1 ∪ pieceUnion L

lemma measurableSet_pieceUnion :
    ∀ L : List (Set (E n) × (E n →L[ℝ] E n)), (∀ p ∈ L, MeasurableSet p.1) →
      MeasurableSet (pieceUnion L)
  | [], _ => MeasurableSet.empty
  | p :: L, h => (h p List.mem_cons_self).union
      (measurableSet_pieceUnion L fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma pieceUnion_subset {R : Set (E n)} :
    ∀ L : List (Set (E n) × (E n →L[ℝ] E n)), (∀ p ∈ L, p.1 ⊆ R) → pieceUnion L ⊆ R
  | [], _ => empty_subset _
  | p :: L, h => union_subset (h p List.mem_cons_self)
      (pieceUnion_subset L fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma disjoint_pieceUnion {s : Set (E n)} :
    ∀ L : List (Set (E n) × (E n →L[ℝ] E n)), (∀ q ∈ L, Disjoint s q.1) →
      Disjoint s (pieceUnion L)
  | [], _ => disjoint_empty _
  | p :: L, h => disjoint_union_right.2 ⟨h p List.mem_cons_self,
      disjoint_pieceUnion L fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

lemma lintegral_pieceUnion (f : E n → ℝ≥0∞) :
    ∀ L : List (Set (E n) × (E n →L[ℝ] E n)), (∀ p ∈ L, MeasurableSet p.1) →
      L.Pairwise (fun p q => Disjoint p.1 q.1) →
      ∫⁻ x in pieceUnion L, f x = (L.map fun p => ∫⁻ x in p.1, f x).sum
  | [], _, _ => by simp [pieceUnion]
  | p :: L, hm, hd => by
    rw [List.pairwise_cons] at hd
    have hmL : ∀ q ∈ L, MeasurableSet q.1 := fun q hq => hm q (List.mem_cons_of_mem _ hq)
    rw [pieceUnion, lintegral_union (measurableSet_pieceUnion L hmL)
      (disjoint_pieceUnion L hd.1), lintegral_pieceUnion f L hmL hd.2]
    simp

section Realization

variable {T : Lam n} {M : ℝ≥0} {lo hi : Fin n → ℝ} {c : E n} {ε : ℝ} {v : E n → E n}
  {L : List (Set (E n) × (E n →L[ℝ] E n))}

lemma IsRealization.lintegral_pieceUnion (h : IsRealization T M lo hi c ε v L)
    (φ : (E n →L[ℝ] E n) → ℝ≥0∞) :
    ∫⁻ x in pieceUnion L, φ (fderiv ℝ v x) = pieceSum φ L := by
  rw [Rigidity.Laminate.lintegral_pieceUnion _ L (fun p hp => (h.pieces p hp).1.measurableSet)
    h.disj, pieceSum]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [setLIntegral_congr_fun (h.pieces p hp).1.measurableSet fun x hx =>
    congrArg φ ((h.pieces p hp).2.2 x hx), setLIntegral_const, mul_comm]

lemma IsRealization.pieceSum_le_lintegral (h : IsRealization T M lo hi c ε v L)
    (φ : (E n →L[ℝ] E n) → ℝ≥0∞) :
    pieceSum φ L ≤ ∫⁻ x in box lo hi, φ (fderiv ℝ v x) := by
  rw [← h.lintegral_pieceUnion φ]
  exact lintegral_mono_set (pieceUnion_subset L fun p hp => (h.pieces p hp).2.1)

/-- The part of the box not covered by the pieces has measure at most `ε |R|`. -/
lemma IsRealization.volume_diff_le (h : IsRealization T M lo hi c ε v L) (hT : T.Valid) :
    volume (box lo hi \ pieceUnion L) ≤ ENNReal.ofReal ε * volume (box lo hi) := by
  have hU : pieceUnion L ⊆ box lo hi := pieceUnion_subset L fun p hp => (h.pieces p hp).2.1
  have hUm := measurableSet_pieceUnion L fun p hp => (h.pieces p hp).1.measurableSet
  have hvolU : volume (pieceUnion L) = pieceSum (fun _ => 1) L := by
    rw [← h.lintegral_pieceUnion (fun _ => 1), setLIntegral_one]
  have hlow := h.lower (fun _ => 1)
  rw [Lam.avg_one T hT, Lam.sup_one, mul_one, mul_one, ← hvolU] at hlow
  rw [measure_sdiff hU hUm.nullMeasurableSet ((measure_mono hU).trans_lt
    (volume_box_lt_top lo hi)).ne, tsub_le_iff_left]
  exact hlow

/-- Upper bound for `∫_R φ(Dv)` when `φ ≤ K` on the ball `‖X‖ ≤ M`. -/
lemma IsRealization.lintegral_le (h : IsRealization T M lo hi c ε v L) (hT : T.Valid)
    (φ : (E n →L[ℝ] E n) → ℝ≥0∞) {K : ℝ≥0∞} (hK : ∀ X : E n →L[ℝ] E n, ‖X‖ ≤ M → φ X ≤ K) :
    ∫⁻ x in box lo hi, φ (fderiv ℝ v x) ≤
      volume (box lo hi) * T.avg φ + K * (ENNReal.ofReal ε * volume (box lo hi)) := by
  have hU : pieceUnion L ⊆ box lo hi := pieceUnion_subset L fun p hp => (h.pieces p hp).2.1
  have hUm := measurableSet_pieceUnion L fun p hp => (h.pieces p hp).1.measurableSet
  rw [← union_sdiff_cancel hU, lintegral_union ((measurableSet_box lo hi).diff hUm)
    disjoint_sdiff_right, union_sdiff_cancel hU, h.lintegral_pieceUnion φ]
  refine add_le_add (h.upper φ) ?_
  calc ∫⁻ x in box lo hi \ pieceUnion L, φ (fderiv ℝ v x)
      ≤ ∫⁻ _ in box lo hi \ pieceUnion L, K :=
        lintegral_mono fun x => hK _ (norm_fderiv_le_of_lipschitz ℝ h.lip)
    _ = K * volume (box lo hi \ pieceUnion L) := setLIntegral_const _ _
    _ ≤ K * (ENNReal.ofReal ε * volume (box lo hi)) := by gcongr; exact h.volume_diff_le hT

end Realization

/-! ### Frobenius norms of linear maps -/

lemma mfrob_msym_toMat_le (X : E n →L[ℝ] E n) : mfrob (msym (toMat X)) ≤ √n * ‖X‖ :=
  (mfrob_msym_le_mfrob _).trans ((mfrob_toMat X).le.trans (fnorm_le_sqrt_mul_opNorm X))

/-- `|A_pq - A_qp| ≤ 2 |A|`. -/
lemma abs_sub_le_two_mfrob (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    |A p q - A q p| ≤ 2 * mfrob A := by
  have h1 := abs_apply_le_mfrob A p q
  have h2 := abs_apply_le_mfrob A q p
  calc |A p q - A q p| ≤ |A p q| + |A q p| := abs_sub _ _
    _ ≤ 2 * mfrob A := by linarith

/-! ### The laminate of the notes -/

/-- The standard basis vector `e_i`. -/
abbrev eb (i : Fin n) : E n := EuclideanSpace.single i 1

/-- `P = e_p ⊗ e_q + e_q ⊗ e_p` (symmetric). -/
def Pm (p q : Fin n) : E n →L[ℝ] E n := rankOne (eb p) q + rankOne (eb q) p

/-- `Q = e_p ⊗ e_q - e_q ⊗ e_p` (skew). -/
def Qm (p q : Fin n) : E n →L[ℝ] E n := rankOne (eb p) q - rankOne (eb q) p

/-- `A_{x,y} = x P + y Q`, with entries `(p,q) = x + y`, `(q,p) = x - y`. -/
def Axy (p q : Fin n) (x y : ℝ) : E n →L[ℝ] E n := x • Pm p q + y • Qm p q

lemma rankOne_smul (t : ℝ) (a : E n) (k : Fin n) : rankOne (t • a) k = t • rankOne a k := by
  ext x : 1
  simp only [rankOne_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [smul_comm]

lemma fnorm_rankOne (a : E n) (k : Fin n) : fnorm (rankOne a k) = ‖a‖ := by
  rw [fnorm, Finset.sum_eq_single k (fun i _ hik => by simp [hik]) (by simp)]
  simp

lemma toMat_smul (c : ℝ) (X : E n →L[ℝ] E n) : toMat (c • X) = c • toMat X := by
  ext i j
  rfl

variable {p q : Fin n}

lemma toMat_Axy_pq (hpq : p ≠ q) (x y : ℝ) : toMat (Axy p q x y) p q = x + y := by
  simp [Axy, Pm, Qm, hpq]

lemma toMat_Axy_qp (hpq : p ≠ q) (x y : ℝ) : toMat (Axy p q x y) q p = x - y := by
  simp [Axy, Pm, Qm, Ne.symm hpq, sub_eq_add_neg]

lemma toMat_sub (X Y : E n →L[ℝ] E n) : toMat (X - Y) = toMat X - toMat Y := by
  ext i j
  rfl

lemma toMat_rankOne_eb (a b i j : Fin n) :
    toMat (rankOne (eb a) b) i j = if i = a ∧ j = b then 1 else 0 := by
  simp only [toMat_apply, rankOne_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hj : j = b
  · subst hj
    by_cases hi : i = a <;> simp [hi]
  · have hj' : b ≠ j := fun h => hj h.symm
    simp [hj, hj']

lemma transpose_toMat_Qm (p q : Fin n) : (toMat (Qm p q)).transpose = -toMat (Qm p q) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Qm, toMat_sub, Matrix.sub_apply,
    toMat_rankOne_eb]
  by_cases h1 : j = p <;> by_cases h2 : i = q <;> by_cases h3 : i = p <;> by_cases h4 : j = q <;>
    simp [h1, h2, h3, h4, and_comm]

/-- The laminate `ν^J` of the notes, started at `A_{s,0}`: at each level
`δ_{s,0} ⇝ 1/3 δ_{0,s} + 2/3 δ_{3s/2,-s/2}` (normal `e_p`) and
`δ_{3s/2,-s/2} ⇝ 1/4 δ_{0,-2s} + 3/4 δ_{2s,0}` (normal `e_q`). -/
def lamT (p q : Fin n) : ℕ → ℝ → Lam n
  | 0, s => Lam.leaf (Axy p q s 0)
  | J + 1, s => Lam.split (1 / 3) ((-3 * s) • eb q) p (Lam.leaf (Axy p q 0 s))
      (Lam.split (1 / 4) ((-4 * s) • eb p) q (Lam.leaf (Axy p q 0 (-2 * s))) (lamT p q J (2 * s)))

lemma bary_lamT (p q : Fin n) : ∀ (J : ℕ) (s : ℝ), (lamT p q J s).bary = Axy p q s 0
  | 0, _ => rfl
  | J + 1, s => by
    simp only [lamT, Lam.bary, bary_lamT p q J, Axy]
    module

lemma valid_lamT (p q : Fin n) : ∀ (J : ℕ) (s : ℝ), (lamT p q J s).Valid
  | 0, _ => trivial
  | J + 1, s => by
    refine ⟨by norm_num, by norm_num, ?_, trivial, by norm_num, by norm_num, ?_, trivial,
      valid_lamT p q J (2 * s)⟩
    · simp only [Lam.bary, bary_lamT, Axy, Pm, Qm, rankOne_smul]
      module
    · simp only [Lam.bary, bary_lamT, Axy, Pm, Qm, rankOne_smul]
      module

lemma avg_lamT_succ (φ : (E n →L[ℝ] E n) → ℝ≥0∞) (J : ℕ) (s : ℝ) :
    (lamT p q (J + 1) s).avg φ = ENNReal.ofReal (1 / 3) * φ (Axy p q 0 s) +
      ENNReal.ofReal (2 / 3) * (ENNReal.ofReal (1 / 4) * φ (Axy p q 0 (-2 * s)) +
        ENNReal.ofReal (3 / 4) * (lamT p q J (2 * s)).avg φ) := by
  simp only [lamT, Lam.avg]
  norm_num

/-- The positive part of `F_pq - F_qp`. -/
def φp (p q : Fin n) (X : E n →L[ℝ] E n) : ℝ≥0∞ := ENNReal.ofReal (toMat X p q - toMat X q p)

/-- The negative part of `F_pq - F_qp`. -/
def φm (p q : Fin n) (X : E n →L[ℝ] E n) : ℝ≥0∞ := ENNReal.ofReal (toMat X q p - toMat X p q)

/-- The Frobenius norm of the symmetric part. -/
def φs (X : E n →L[ℝ] E n) : ℝ≥0∞ := ENNReal.ofReal (mfrob (msym (toMat X)))

lemma φp_Axy (hpq : p ≠ q) (x y : ℝ) : φp p q (Axy p q x y) = ENNReal.ofReal (2 * y) := by
  rw [φp, toMat_Axy_pq hpq, toMat_Axy_qp hpq]
  ring_nf

lemma φm_Axy (hpq : p ≠ q) (x y : ℝ) : φm p q (Axy p q x y) = ENNReal.ofReal (-(2 * y)) := by
  rw [φm, toMat_Axy_pq hpq, toMat_Axy_qp hpq]
  ring_nf

lemma avg_lamT_φp (hpq : p ≠ q) : ∀ (J : ℕ) (s : ℝ), 0 ≤ s →
    (lamT p q J s).avg (φp p q) = ENNReal.ofReal (2 * J * s / 3)
  | 0, s, _ => by simp [lamT, Lam.avg, φp_Axy hpq]
  | J + 1, s, hs => by
    rw [avg_lamT_succ, avg_lamT_φp hpq J (2 * s) (by positivity), φp_Axy hpq, φp_Axy hpq,
      ENNReal.ofReal_of_nonpos (by linarith : 2 * (-2 * s) ≤ 0), mul_zero, zero_add,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    push_cast
    ring

lemma avg_lamT_φm (hpq : p ≠ q) : ∀ (J : ℕ) (s : ℝ), 0 ≤ s →
    (lamT p q J s).avg (φm p q) = ENNReal.ofReal (2 * J * s / 3)
  | 0, s, _ => by simp [lamT, Lam.avg, φm_Axy hpq]
  | J + 1, s, hs => by
    rw [avg_lamT_succ, avg_lamT_φm hpq J (2 * s) (by positivity), φm_Axy hpq, φm_Axy hpq,
      ENNReal.ofReal_of_nonpos (by linarith : -(2 * s) ≤ 0), mul_zero, zero_add,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num [hs]) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num [hs])]
    congr 1
    push_cast
    ring

lemma φs_Axy_zero_left (y : ℝ) : φs (Axy p q 0 y) = 0 := by
  have : msym (toMat (Axy p q 0 y)) = 0 := by
    simp only [Axy, zero_smul, zero_add, toMat_smul, msym, Matrix.transpose_smul,
      transpose_toMat_Qm, smul_neg, add_neg_cancel, smul_zero]
  simp [φs, this, mfrob]

lemma φs_Axy_le (x : ℝ) : φs (Axy p q x 0) ≤ ENNReal.ofReal (2 * |x|) := by
  refine ENNReal.ofReal_le_ofReal ((mfrob_msym_le_mfrob _).trans ?_)
  rw [mfrob_toMat, Axy, zero_smul, add_zero, fnorm_smul]
  have h := fnorm_add_le (rankOne (eb p) q) (rankOne (eb q) p)
  rw [fnorm_rankOne, fnorm_rankOne] at h
  have : fnorm (Pm p q) ≤ 2 := by
    simpa [Pm] using h.trans (by norm_num)
  nlinarith [abs_nonneg x]

lemma avg_lamT_φs_le : ∀ (J : ℕ) (s : ℝ), 0 ≤ s →
    (lamT p q J s).avg φs ≤ ENNReal.ofReal (2 * s)
  | 0, s, hs => by
    simpa [lamT, Lam.avg, abs_of_nonneg hs] using φs_Axy_le (p := p) (q := q) s
  | J + 1, s, hs => by
    rw [avg_lamT_succ, φs_Axy_zero_left, φs_Axy_zero_left, mul_zero, mul_zero, zero_add,
      zero_add]
    calc ENNReal.ofReal (2 / 3) * (ENNReal.ofReal (3 / 4) * (lamT p q J (2 * s)).avg φs)
        ≤ ENNReal.ofReal (2 / 3) * (ENNReal.ofReal (3 / 4) * ENNReal.ofReal (2 * (2 * s))) := by
          gcongr
          exact avg_lamT_φs_le J (2 * s) (by positivity)
      _ = ENNReal.ofReal (2 * s) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring

lemma Lam.sup_ne_top (φ : (E n →L[ℝ] E n) → ℝ≥0∞) (h : ∀ X, φ X ≠ ⊤) :
    ∀ T : Lam n, T.sup φ ≠ ⊤
  | Lam.leaf F => h F
  | Lam.split _ _ _ l r => (max_lt (lt_top_iff_ne_top.2 (Lam.sup_ne_top φ h l))
      (lt_top_iff_ne_top.2 (Lam.sup_ne_top φ h r))).ne

/-! ### The counterexample -/

lemma volume_box_zero_one : volume (box (0 : Fin n → ℝ) 1) = 1 := by
  simp [volume_box]

/-- `|Du - A| ≥ φ(Du)/2` with `φ = φp` if `A_pq ≤ A_qp` and `φ = φm` otherwise. -/
lemma half_φ_le (A : Matrix (Fin n) (Fin n) ℝ) (X : E n →L[ℝ] E n) :
    ENNReal.ofReal (1 / 2) * (if A p q - A q p ≤ 0 then φp p q X else φm p q X) ≤
      ENNReal.ofReal (mfrob (toMat X - A)) := by
  have h := abs_sub_le_two_mfrob (toMat X - A) p q
  simp only [Matrix.sub_apply] at h
  split_ifs with hc
  · rw [φp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := le_abs_self ((toMat X p q - A p q) - (toMat X q p - A q p))
    linarith
  · rw [φm, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := neg_abs_le ((toMat X p q - A p q) - (toMat X q p - A q p))
    linarith

/-- **Korn's inequality fails in `L¹`**, quantitative form: for `n ≥ 2` and every `N` there is a
Lipschitz map `u : ℝⁿ → ℝⁿ`, linear off the unit cube `Q`, with `∫_Q |sym Du| ≤ 3` and
`∫_Q |Du - A| ≥ N` for every matrix `A`. -/
theorem exists_korn_L1_bounds (hn : 2 ≤ n) (N : ℝ) :
    ∃ (K : ℝ≥0) (u : E n → E n) (F : E n →L[ℝ] E n), LipschitzWith K u ∧
      (∀ x ∉ box (0 : Fin n → ℝ) 1, u x = F x) ∧
      ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x)))) ≤
        ENNReal.ofReal 3 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, ENNReal.ofReal N ≤
        ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ u x) - A)) := by
  have : NeZero n := ⟨by omega⟩
  set p : Fin n := ⟨0, by omega⟩
  set q : Fin n := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  set N' := max N 0
  set J : ℕ := ⌈3 * N'⌉₊ + 2
  set T := lamT p q J 1
  have hT : T.Valid := valid_lamT p q J 1
  obtain ⟨M, hM⟩ := exists_realization T hT
  have hSp := Lam.sup_ne_top (φp p q) (fun _ => ENNReal.ofReal_ne_top) T
  have hSm := Lam.sup_ne_top (φm p q) (fun _ => ENNReal.ofReal_ne_top) T
  set B : ℝ := √n * M + (T.sup (φp p q)).toReal + (T.sup (φm p q)).toReal
  have hB0 : 0 ≤ B := by positivity
  set ε : ℝ := 1 / (B + 1)
  have hε : 0 < ε := by positivity
  have hεle : ∀ t : ℝ, 0 ≤ t → t ≤ B → ε * t ≤ 1 := fun t ht0 ht => by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  obtain ⟨v, L, hR⟩ := hM 0 1 (fun _ => by norm_num) 0 ε hε
  have hvol := volume_box_zero_one (n := n)
  -- the symmetric part
  have hsym : ∫⁻ x in box (0 : Fin n → ℝ) 1, φs (fderiv ℝ v x) ≤ ENNReal.ofReal 3 := by
    refine (hR.lintegral_le hT φs (K := ENNReal.ofReal (√n * M)) fun X hX =>
      ENNReal.ofReal_le_ofReal ((mfrob_msym_toMat_le X).trans (by gcongr))).trans ?_
    rw [hvol, one_mul, mul_one, ← ENNReal.ofReal_mul (by positivity)]
    calc T.avg φs + ENNReal.ofReal (√n * M * ε) ≤ ENNReal.ofReal 2 + ENNReal.ofReal 1 := by
          gcongr
          · simpa using avg_lamT_φs_le (p := p) (q := q) J 1 zero_le_one
          · rw [mul_comm]
            have h1 : 0 ≤ (T.sup (φp p q)).toReal := ENNReal.toReal_nonneg
            have h2 : 0 ≤ (T.sup (φm p q)).toReal := ENNReal.toReal_nonneg
            exact hεle _ (by positivity) (by simp only [B]; linarith)
      _ = ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  -- the skew part: `∫ φ(Dv) ≥ 2J/3 - 1` for `φ = φp, φm`
  have hφ : ∀ φ, (φ = φp p q ∨ φ = φm p q) →
      ENNReal.ofReal (2 * J / 3 - 1) ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, φ (fderiv ℝ v x) := by
    intro φ hφ
    have havg : T.avg φ = ENNReal.ofReal (2 * J / 3) := by
      rcases hφ with rfl | rfl
      · rw [avg_lamT_φp hpq J 1 zero_le_one, mul_one]
      · rw [avg_lamT_φm hpq J 1 zero_le_one, mul_one]
    have hsup : ENNReal.ofReal ε * T.sup φ ≤ 1 := by
      have hne : T.sup φ ≠ ⊤ := by rcases hφ with rfl | rfl <;> assumption
      rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (hεle _ ENNReal.toReal_nonneg ?_)
      have h1 : 0 ≤ (T.sup (φp p q)).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (T.sup (φm p q)).toReal := ENNReal.toReal_nonneg
      have h3 : 0 ≤ √n * M := by positivity
      rcases hφ with rfl | rfl
      · simp only [B]; linarith
      · simp only [B]; linarith
    have hlow := hR.lower φ
    rw [hvol, one_mul, mul_one, havg] at hlow
    refine le_trans ?_ (hR.pieceSum_le_lintegral φ)
    rw [ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1), ENNReal.ofReal_one]
    calc ENNReal.ofReal (2 * J / 3) - 1 ≤ ENNReal.ofReal (2 * J / 3) - ENNReal.ofReal ε * T.sup φ :=
          tsub_le_tsub_left hsup _
      _ ≤ pieceSum φ L := by
          rw [tsub_le_iff_right]
          simpa using hlow
  -- the comparison
  have hJ : 3 * N' + 2 ≤ (J : ℝ) := by
    simp only [J]
    push_cast
    linarith [Nat.le_ceil (3 * N')]
  refine ⟨M, v, T.bary, hR.lip, fun x hx => by rw [hR.outside x hx, add_zero], hsym,
    fun A => ?_⟩
  calc ENNReal.ofReal N ≤ ENNReal.ofReal (1 / 2 * (2 * J / 3 - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : N ≤ N' := le_max_left _ _
        nlinarith
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * J / 3 - 1) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal (1 / 2) * ∫⁻ x in box (0 : Fin n → ℝ) 1,
          (if A p q - A q p ≤ 0 then φp p q else φm p q) (fderiv ℝ v x) := by
        gcongr
        exact hφ _ (by split_ifs <;> simp)
    _ = ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (1 / 2) *
          (if A p q - A q p ≤ 0 then φp p q else φm p q) (fderiv ℝ v x) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ v x) - A)) := by
        refine lintegral_mono fun x => ?_
        have := half_φ_le (p := p) (q := q) A (fderiv ℝ v x)
        split_ifs at this ⊢ <;> exact this

/-- **Korn's inequality fails in `L¹`** (Section 4 of the notes): for `n ≥ 2` and every `C` there
is a Lipschitz map `u : ℝⁿ → ℝⁿ`, linear off the unit cube `Q`, with
`C ∫_Q |sym Du| < ∫_Q |Du - A|` for every matrix `A`. -/
theorem exists_korn_L1_counterexample (hn : 2 ≤ n) (C : ℝ) :
    ∃ (K : ℝ≥0) (u : E n → E n) (F : E n →L[ℝ] E n), LipschitzWith K u ∧
      (∀ x ∉ box (0 : Fin n → ℝ) 1, u x = F x) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        ENNReal.ofReal C * ∫⁻ x in box (0 : Fin n → ℝ) 1,
            ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x)))) <
          ∫⁻ x in box (0 : Fin n → ℝ) 1, ENNReal.ofReal (mfrob (toMat (fderiv ℝ u x) - A)) := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨K, u, F, hl, ho, hs, hA⟩ := exists_korn_L1_bounds hn (3 * C' + 1)
  refine ⟨K, u, F, hl, ho, fun A => ?_⟩
  calc ENNReal.ofReal C * ∫⁻ x in box (0 : Fin n → ℝ) 1,
          ENNReal.ofReal (mfrob (msym (toMat (fderiv ℝ u x))))
      ≤ ENNReal.ofReal C' * ENNReal.ofReal 3 := by
        gcongr
        exact le_max_left _ _
    _ = ENNReal.ofReal (3 * C') := by rw [← ENNReal.ofReal_mul hC']; ring_nf
    _ < ENNReal.ofReal (3 * C' + 1) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        linarith
    _ ≤ _ := hA A

end Rigidity.Laminate
