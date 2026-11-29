/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.LaminateStep

/-!
# Laminates, step 3: laminate trees and their realization by Lipschitz maps

A laminate (with coordinate normals) is a finite binary tree `Lam n`: a leaf is a matrix `F`, a
node `split θ a k l r` splits its barycenter `θ A + (1-θ) B` into the barycenters `A` of `l` and
`B` of `r`, with `A - B = a ⊗ e_k` (`Lam.Valid`). Instead of indexing the leaves, we use, for any
`φ : (E n →L[ℝ] E n) → [0, ∞]`, the average `T.avg φ = ∑_ℓ w_ℓ φ(F_ℓ)` and the maximum
`T.sup φ = max_ℓ φ(F_ℓ)` over the leaves.

**Realization** (`exists_realization`, iterating Lemma 4.2 of the notes). For a valid tree `T`
there is `M` such that for every box `R`, every `c` and every `ε > 0` there are an `M`-Lipschitz
`v` with `v(x) = T.bary x + c` off `R`, and a finite list of pairwise disjoint open pieces
`(U, G)`, `U ⊆ R`, with `Dv = G` on `U`, such that for every `φ`
`∑ |U| φ(G) ≤ |R| T.avg φ ≤ ∑ |U| φ(G) + ε |R| T.sup φ`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace Rigidity.Laminate

variable {n : ℕ}

/-! ### Laminate trees -/

/-- A laminate with coordinate normals: a leaf, or a split with weight `θ` in the rank-one
direction `a ⊗ e_k`. -/
inductive Lam (n : ℕ) : Type where
  | leaf (F : E n →L[ℝ] E n) : Lam n
  | split (θ : ℝ) (a : E n) (k : Fin n) (l r : Lam n) : Lam n

namespace Lam

/-- The barycenter. -/
def bary : Lam n → E n →L[ℝ] E n
  | leaf F => F
  | split θ _ _ l r => θ • l.bary + (1 - θ) • r.bary

/-- Validity: weights in `(0, 1)` and rank-one splittings. -/
def Valid : Lam n → Prop
  | leaf _ => True
  | split θ a k l r => 0 < θ ∧ θ < 1 ∧ l.bary - r.bary = rankOne a k ∧ l.Valid ∧ r.Valid

/-- `∑_ℓ w_ℓ φ(F_ℓ)`, the integral of `φ` against the laminate. -/
def avg (φ : (E n →L[ℝ] E n) → ℝ≥0∞) : Lam n → ℝ≥0∞
  | leaf F => φ F
  | split θ _ _ l r => ENNReal.ofReal θ * l.avg φ + ENNReal.ofReal (1 - θ) * r.avg φ

/-- `max_ℓ φ(F_ℓ)` over the leaves. -/
def sup (φ : (E n →L[ℝ] E n) → ℝ≥0∞) : Lam n → ℝ≥0∞
  | leaf F => φ F
  | split _ _ _ l r => max (l.sup φ) (r.sup φ)

lemma ofReal_add_ofReal_one_sub {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ENNReal.ofReal θ + ENNReal.ofReal (1 - θ) = 1 := by
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma avg_le_sup (φ : (E n →L[ℝ] E n) → ℝ≥0∞) : ∀ T : Lam n, T.Valid → T.avg φ ≤ T.sup φ
  | leaf _, _ => le_rfl
  | split θ a k l r, ⟨h0, h1, _, hl, hr⟩ => by
    calc ENNReal.ofReal θ * l.avg φ + ENNReal.ofReal (1 - θ) * r.avg φ
        ≤ ENNReal.ofReal θ * max (l.sup φ) (r.sup φ) +
            ENNReal.ofReal (1 - θ) * max (l.sup φ) (r.sup φ) := by
          gcongr
          · exact (avg_le_sup φ l hl).trans (le_max_left _ _)
          · exact (avg_le_sup φ r hr).trans (le_max_right _ _)
      _ = max (l.sup φ) (r.sup φ) := by
          rw [← add_mul, ofReal_add_ofReal_one_sub h0.le h1.le, one_mul]

lemma avg_one : ∀ T : Lam n, T.Valid → T.avg (fun _ => 1) = 1
  | leaf _, _ => rfl
  | split θ a k l r, ⟨h0, h1, _, hl, hr⟩ => by
    simp only [avg, avg_one l hl, avg_one r hr, mul_one]
    exact ofReal_add_ofReal_one_sub h0.le h1.le

lemma sup_one : ∀ T : Lam n, T.sup (fun _ => 1) = 1
  | leaf _ => rfl
  | split _ _ _ l r => by simp only [sup, sup_one l, sup_one r, max_self]

end Lam

lemma stepLin_true_eq {θ : ℝ} {a : E n} {k : Fin n} {A B : E n →L[ℝ] E n}
    (h : A - B = rankOne a k) : stepLin (θ • A + (1 - θ) • B) a k θ true = A := by
  simp only [stepLin, ↓reduceIte, ← h]
  module

lemma stepLin_false_eq {θ : ℝ} {a : E n} {k : Fin n} {A B : E n →L[ℝ] E n}
    (h : A - B = rankOne a k) : stepLin (θ • A + (1 - θ) • B) a k θ false = B := by
  simp only [stepLin, Bool.false_eq_true, ↓reduceIte, ← h]
  module

/-! ### Sums over pieces -/

/-- `∑ |U| φ(G)` over a list of pieces `(U, G)`. -/
def pieceSum (φ : (E n →L[ℝ] E n) → ℝ≥0∞) (L : List (Set (E n) × (E n →L[ℝ] E n))) : ℝ≥0∞ :=
  (L.map fun p => volume p.1 * φ p.2).sum

lemma pieceSum_flatMap {α : Type*} (φ : (E n →L[ℝ] E n) → ℝ≥0∞)
    (g : α → List (Set (E n) × (E n →L[ℝ] E n))) (l : List α) :
    pieceSum φ (l.flatMap g) = (l.map fun q => pieceSum φ (g q)).sum := by
  induction l with
  | nil => simp [pieceSum]
  | cons q l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [pieceSum, List.map_append, List.sum_append]

/-- The properties of a realization of `T` on `box lo hi` with boundary constant `c`. -/
structure IsRealization (T : Lam n) (M : ℝ≥0) (lo hi : Fin n → ℝ) (c : E n) (ε : ℝ)
    (v : E n → E n) (L : List (Set (E n) × (E n →L[ℝ] E n))) : Prop where
  lip : LipschitzWith M v
  outside : ∀ x ∉ box lo hi, v x = T.bary x + c
  pieces : ∀ p ∈ L, IsOpen p.1 ∧ p.1 ⊆ box lo hi ∧ ∀ x ∈ p.1, fderiv ℝ v x = p.2
  disj : L.Pairwise fun p q => Disjoint p.1 q.1
  upper : ∀ φ, pieceSum φ L ≤ volume (box lo hi) * T.avg φ
  lower : ∀ φ, volume (box lo hi) * T.avg φ ≤
    pieceSum φ L + ENNReal.ofReal ε * volume (box lo hi) * T.sup φ

/-- The error bookkeeping of one splitting, in `[0, ∞]`. -/
lemma lower_aux {θb e : ℝ} (hθb : θb ≤ 1) (he : 0 ≤ e) {R V A s sT Sm : ℝ≥0∞}
    (hge : ENNReal.ofReal (θb - e) * R ≤ V) (hle : V ≤ ENNReal.ofReal θb * R)
    (hlow : V * A ≤ Sm + ENNReal.ofReal e * V * s) (hAs : A ≤ s) (hs : s ≤ sT) :
    ENNReal.ofReal θb * R * A ≤ Sm + ENNReal.ofReal (2 * e) * R * sT := by
  have h1 : ENNReal.ofReal θb * R ≤ V + ENNReal.ofReal e * R := by
    calc ENNReal.ofReal θb * R ≤ (ENNReal.ofReal (θb - e) + ENNReal.ofReal e) * R := by
          gcongr
          simpa using ENNReal.ofReal_add_le (p := θb - e) (q := e)
      _ = ENNReal.ofReal (θb - e) * R + ENNReal.ofReal e * R := add_mul _ _ _
      _ ≤ V + ENNReal.ofReal e * R := by gcongr
  have hV : V ≤ R := hle.trans (mul_le_of_le_one_left (zero_le) (ENNReal.ofReal_le_one.2 hθb))
  calc ENNReal.ofReal θb * R * A ≤ (V + ENNReal.ofReal e * R) * A := by gcongr
    _ = V * A + ENNReal.ofReal e * R * A := add_mul _ _ _
    _ ≤ (Sm + ENNReal.ofReal e * V * s) + ENNReal.ofReal e * R * sT := by
        gcongr
        exact hAs.trans hs
    _ ≤ (Sm + ENNReal.ofReal e * R * sT) + ENNReal.ofReal e * R * sT := by gcongr
    _ = Sm + ENNReal.ofReal (2 * e) * R * sT := by
        rw [two_mul, ENNReal.ofReal_add he he]
        ring

/-! ### Realization -/

/-- **Realization of a laminate** by Lipschitz maps on boxes (iterating Lemma 4.2). -/
theorem exists_realization [NeZero n] : ∀ T : Lam n, T.Valid → ∃ M : ℝ≥0,
    ∀ (lo hi : Fin n → ℝ), (∀ i, lo i < hi i) → ∀ (c : E n) (ε : ℝ), 0 < ε →
    ∃ (v : E n → E n) (L : List (Set (E n) × (E n →L[ℝ] E n))),
      IsRealization T M lo hi c ε v L
  | Lam.leaf F, _ => by
    refine ⟨‖F‖₊, fun lo hi _ c ε _ => ⟨fun x => F x + c, [(box lo hi, F)], ?_⟩⟩
    refine ⟨?_, fun x _ => rfl, ?_, List.pairwise_singleton _ _, fun φ => ?_, fun φ => ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_add_right]
      exact F.lipschitzWith.dist_le_mul x y
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨isOpen_box lo hi, subset_rfl, fun x _ => (F.hasFDerivAt.add_const c).fderiv⟩
    · simp [pieceSum, Lam.avg]
    · simp only [pieceSum, Lam.avg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      exact le_self_add
  | Lam.split θ a k l r, ⟨hθ0, hθ1, hab, hl, hr⟩ => by
    classical
    obtain ⟨Ml, hMl⟩ := exists_realization l hl
    obtain ⟨Mr, hMr⟩ := exists_realization r hr
    set F : E n →L[ℝ] E n := θ • l.bary + (1 - θ) • r.bary with hF
    refine ⟨max (‖F‖₊ + ‖a‖₊) (max Ml Mr), fun lo hi hlh c ε hε => ?_⟩
    set M := max (‖F‖₊ + ‖a‖₊) (max Ml Mr)
    have he : 0 < ε / 4 := by positivity
    obtain ⟨v0, S, blo, bhi, bc, hlip0, hout0, hlt, hsub, haff, hdisj, hge, hle⟩ :=
      exists_lamination_step F c a k hθ0 hθ1 hlh he
    -- the subtrees
    let sub : Bool → Lam n := fun b => if b then l else r
    let Msub : Bool → ℝ≥0 := fun b => if b then Ml else Mr
    have hMsub : ∀ b, Msub b ≤ M := fun b => by
      cases b
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
    have hbary : ∀ b, stepLin F a k θ b = (sub b).bary := fun b => by
      cases b
      · exact stepLin_false_eq hab
      · exact stepLin_true_eq hab
    have hrec : ∀ b, ∀ m ∈ S, ∃ (w : E n → E n) (L' : List (Set (E n) × (E n →L[ℝ] E n))),
        IsRealization (sub b) (Msub b) (blo b m) (bhi b m) (bc b m) (ε / 4) w L' := by
      intro b m hm
      cases b
      · exact hMr _ _ (hlt false m hm) _ _ he
      · exact hMl _ _ (hlt true m hm) _ _ he
    choose! W Lq hW using hrec
    -- gluing
    set s : Finset (Bool × ℤ) := Finset.univ ×ˢ S
    have hs : ∀ q ∈ s, q.2 ∈ S := fun q hq => (Finset.mem_product.1 hq).2
    set Rq : Bool × ℤ → Set (E n) := fun q => box (blo q.1 q.2) (bhi q.1 q.2)
    set v := glue s Rq v0 fun q => W q.1 q.2
    set Lall := s.toList.flatMap fun q => Lq q.1 q.2
    -- on the closure of a good box, `v0` is affine
    have hv0cl : ∀ q ∈ s, EqOn v0 (fun x => (sub q.1).bary x + bc q.1 q.2) (closure (Rq q)) := by
      intro q hq
      refine EqOn.closure (fun x hx => ?_) hlip0.continuous (by fun_prop)
      rw [haff q.1 q.2 (hs q hq) x hx, hbary]
    have hglue_lip : LipschitzWith M v := by
      refine lipschitzWith_glue hdisj (fun q _ => isOpen_box _ _)
        (hlip0.weaken (le_max_left _ _)) (fun q hq => (hW q.1 q.2 (hs q hq)).lip.weaken
          (hMsub q.1)) fun q hq z hz => ?_
      rw [hv0cl q hq (frontier_subset_closure hz), (hW q.1 q.2 (hs q hq)).outside z
        fun hzR => (isOpen_box _ _).inter_frontier_eq.subset ⟨hzR, hz⟩]
    have hv_out : ∀ x ∉ box lo hi, v x = (Lam.split θ a k l r).bary x + c := by
      intro x hx
      rw [show v x = glue s Rq v0 (fun q => W q.1 q.2) x from rfl,
        glue_apply_of_forall_notMem fun q hq hxq => hx (hsub q.1 q.2 (hs q hq) hxq), hout0 x hx]
      rfl
    have hpieces : ∀ p ∈ Lall, IsOpen p.1 ∧ p.1 ⊆ box lo hi ∧ ∀ x ∈ p.1, fderiv ℝ v x = p.2 := by
      intro p hp
      obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 hp
      rw [Finset.mem_toList] at hq
      obtain ⟨hpo, hpR, hpd⟩ := (hW q.1 q.2 (hs q hq)).pieces p hpq
      refine ⟨hpo, hpR.trans (hsub q.1 q.2 (hs q hq)), fun x hx => ?_⟩
      rw [(glue_eventuallyEq hdisj hq (isOpen_box _ _) (hpR hx)).fderiv_eq]
      exact hpd x hx
    have hdisjL : Lall.Pairwise fun p q => Disjoint p.1 q.1 := by
      refine List.pairwise_flatMap.2 ⟨fun q hq => (hW q.1 q.2 (hs q (Finset.mem_toList.1 hq))).disj,
        (Finset.nodup_toList s).imp_of_mem fun {q q'} hq hq' hne p hp p' hp' => ?_⟩
      rw [Finset.mem_toList] at hq hq'
      exact ((hdisj hq hq' hne).mono ((hW q.1 q.2 (hs q hq)).pieces p hp).2.1
        ((hW q'.1 q'.2 (hs q' hq')).pieces p' hp').2.1)
    -- the sums
    have hsum : ∀ φ, pieceSum φ Lall = ∑ b, ∑ m ∈ S, pieceSum φ (Lq b m) := by
      intro φ
      rw [pieceSum_flatMap, Finset.sum_map_toList, Finset.sum_product]
    refine ⟨v, Lall, hglue_lip, hv_out, hpieces, hdisjL, fun φ => ?_, fun φ => ?_⟩
    · -- upper bound
      rw [hsum, Fintype.sum_bool]
      have hb : ∀ b, ∑ m ∈ S, pieceSum φ (Lq b m) ≤
          ENNReal.ofReal (stepW θ b) * volume (box lo hi) * (sub b).avg φ := by
        intro b
        calc ∑ m ∈ S, pieceSum φ (Lq b m)
            ≤ ∑ m ∈ S, volume (box (blo b m) (bhi b m)) * (sub b).avg φ :=
              Finset.sum_le_sum fun m hm => (hW b m hm).upper φ
          _ = (∑ m ∈ S, volume (box (blo b m) (bhi b m))) * (sub b).avg φ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ _ := by gcongr; exact hle b
      calc ∑ m ∈ S, pieceSum φ (Lq true m) + ∑ m ∈ S, pieceSum φ (Lq false m)
          ≤ ENNReal.ofReal θ * volume (box lo hi) * l.avg φ +
              ENNReal.ofReal (1 - θ) * volume (box lo hi) * r.avg φ :=
            add_le_add (hb true) (hb false)
        _ = volume (box lo hi) * (Lam.split θ a k l r).avg φ := by
            simp only [Lam.avg]
            ring
    · -- lower bound
      rw [hsum, Fintype.sum_bool]
      have hb : ∀ b, ENNReal.ofReal (stepW θ b) * volume (box lo hi) * (sub b).avg φ ≤
          ∑ m ∈ S, pieceSum φ (Lq b m) + ENNReal.ofReal (2 * (ε / 4)) * volume (box lo hi) *
            (Lam.split θ a k l r).sup φ := by
        intro b
        have hwb : stepW θ b ≤ 1 := by
          cases b <;> simp only [stepW, Bool.false_eq_true, ↓reduceIte] <;> linarith
        refine lower_aux hwb he.le (hge b) (hle b) ?_ (Lam.avg_le_sup φ _ ?_) ?_
        · calc (∑ m ∈ S, volume (box (blo b m) (bhi b m))) * (sub b).avg φ
              = ∑ m ∈ S, volume (box (blo b m) (bhi b m)) * (sub b).avg φ := Finset.sum_mul _ _ _
            _ ≤ ∑ m ∈ S, (pieceSum φ (Lq b m) + ENNReal.ofReal (ε / 4) *
                  volume (box (blo b m) (bhi b m)) * (sub b).sup φ) :=
                Finset.sum_le_sum fun m hm => (hW b m hm).lower φ
            _ = ∑ m ∈ S, pieceSum φ (Lq b m) + ENNReal.ofReal (ε / 4) *
                  (∑ m ∈ S, volume (box (blo b m) (bhi b m))) * (sub b).sup φ := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        · cases b
          · exact hr
          · exact hl
        · cases b
          · exact le_max_right _ _
          · exact le_max_left _ _
      calc volume (box lo hi) * (Lam.split θ a k l r).avg φ
          = ENNReal.ofReal (stepW θ true) * volume (box lo hi) * (sub true).avg φ +
              ENNReal.ofReal (stepW θ false) * volume (box lo hi) * (sub false).avg φ := by
            simp only [Lam.avg, stepW, sub, Bool.false_eq_true, ↓reduceIte]
            ring
        _ ≤ (∑ m ∈ S, pieceSum φ (Lq true m) + ENNReal.ofReal (2 * (ε / 4)) *
                volume (box lo hi) * (Lam.split θ a k l r).sup φ) +
              (∑ m ∈ S, pieceSum φ (Lq false m) + ENNReal.ofReal (2 * (ε / 4)) *
                volume (box lo hi) * (Lam.split θ a k l r).sup φ) :=
            add_le_add (hb true) (hb false)
        _ = ∑ m ∈ S, pieceSum φ (Lq true m) + ∑ m ∈ S, pieceSum φ (Lq false m) +
              ENNReal.ofReal ε * volume (box lo hi) * (Lam.split θ a k l r).sup φ := by
            have : ENNReal.ofReal ε = ENNReal.ofReal (2 * (ε / 4)) +
                ENNReal.ofReal (2 * (ε / 4)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf
            rw [this]
            ring

end Rigidity.Laminate
