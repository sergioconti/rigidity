/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.Cube

/-!
# Laminates, step 1: boxes, the boundary cutoff and Lipschitz gluing

Tools for the construction of Section 4 of the lecture notes (counterexample to Korn's inequality
in `L¹`), in which all regions are axis-parallel boxes.

* `box lo hi = ∏ᵢ (lo i, hi i)` in `E n`: open, convex, measurable, with
  `volume (box lo hi) = ∏ᵢ (hi i - lo i)`.
* The cutoff `infDist x (box lo hi)ᶜ` vanishes off the box, is `1`-Lipschitz, and is `≥ δ` on the
  box shrunk by `δ` (`le_infDist_compl_box`).
* **Gluing.** If `f` and `g` are `L`-Lipschitz and agree on `frontier U`, then the function equal
  to `g` on `U` and to `f` elsewhere is `L`-Lipschitz (`LipschitzWith.piecewise_of_eqOn_frontier`):
  the segment from a point of `U` to a point outside meets `frontier U`. No convexity is needed
  and the constant does not grow. `glue` replaces `f` by `g i` on finitely many pairwise disjoint
  open sets `R i` (`lipschitzWith_glue`).

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace Rigidity.Laminate

variable {n : ℕ}

/-! ### Boxes -/

/-- The open box `∏ᵢ (lo i, hi i)` in `ℝⁿ`. -/
def box (lo hi : Fin n → ℝ) : Set (E n) :=
  {x | ∀ i, lo i < x i ∧ x i < hi i}

variable {lo hi lo' hi' : Fin n → ℝ}

lemma mem_box {x : E n} : x ∈ box lo hi ↔ ∀ i, lo i < x i ∧ x i < hi i := Iff.rfl

lemma box_eq_preimage (lo hi : Fin n → ℝ) :
    box lo hi = WithLp.ofLp ⁻¹' (univ.pi fun i => Ioo (lo i) (hi i)) := by
  ext x
  simp [box]

lemma measurableSet_box (lo hi : Fin n → ℝ) : MeasurableSet (box lo hi) := by
  rw [box_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
    (PiLp.volume_preserving_ofLp (Fin n)).measurable

lemma isOpen_box (lo hi : Fin n → ℝ) : IsOpen (box lo hi) := by
  have : box lo hi = ⋂ i, ({x : E n | lo i < x i} ∩ {x : E n | x i < hi i}) := by
    ext x
    simp [box]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)

lemma volume_box (lo hi : Fin n → ℝ) :
    volume (box lo hi) = ∏ i, ENNReal.ofReal (hi i - lo i) := by
  have hm : MeasurableSet (univ.pi fun i => Ioo (lo i) (hi i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [box_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    hm.nullMeasurableSet, Real.volume_pi_Ioo]

lemma volume_box_lt_top (lo hi : Fin n → ℝ) : volume (box lo hi) < ⊤ := by
  rw [volume_box]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

lemma volume_box_toReal (h : lo ≤ hi) :
    (volume (box lo hi)).toReal = ∏ i, (hi i - lo i) := by
  rw [volume_box, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.2 (h i))

lemma convex_box (lo hi : Fin n → ℝ) : Convex ℝ (box lo hi) := by
  rw [box_eq_preimage]
  exact (convex_pi fun i _ => convex_Ioo (lo i) (hi i)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

lemma box_subset_box (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : box lo' hi' ⊆ box lo hi :=
  fun _ hx i => ⟨(hlo i).trans_lt (hx i).1, (hx i).2.trans_le (hhi i)⟩

/-- Two boxes are disjoint if their projections to one coordinate axis are. -/
lemma disjoint_box_of_le (i : Fin n) (h : hi i ≤ lo' i) : Disjoint (box lo hi) (box lo' hi') :=
  Set.disjoint_left.2 fun _ hx hx' => lt_irrefl _ (((hx i).2.trans_le h).trans (hx' i).1)

/-! ### The boundary cutoff -/

lemma infDist_compl_box_eq_zero {x : E n} (hx : x ∉ box lo hi) :
    infDist x (box lo hi)ᶜ = 0 :=
  infDist_zero_of_mem hx

lemma compl_box_nonempty [NeZero n] (lo hi : Fin n → ℝ) : (box lo hi)ᶜ.Nonempty := by
  refine ⟨WithLp.toLp 2 fun _ => hi 0, fun hx => ?_⟩
  exact lt_irrefl _ (hx 0).2

/-- On the box shrunk by `δ`, the distance to the complement of the box is at least `δ`. -/
lemma le_infDist_compl_box [NeZero n] {x : E n} {δ : ℝ}
    (hx : ∀ i, lo i + δ ≤ x i ∧ x i ≤ hi i - δ) : δ ≤ infDist x (box lo hi)ᶜ := by
  refine (le_infDist (compl_box_nonempty lo hi)).2 fun y hy => ?_
  simp only [mem_compl_iff, mem_box, not_forall, not_and_or, not_lt] at hy
  obtain ⟨i, hi'⟩ := hy
  have h := abs_apply_sub_le x y i
  rw [dist_eq_norm]
  rcases hi' with h' | h' <;>
    · refine le_trans ?_ h
      rw [le_abs]
      have := hx i
      first | (left; linarith) | (right; linarith)

/-! ### Lipschitz gluing -/

section Gluing

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The segment from a point of `U` to a point outside `U` meets `frontier U`. -/
lemma exists_mem_segment_frontier {U : Set X} {x y : X} (hx : x ∈ U) (hy : y ∉ U) :
    ∃ z ∈ segment ℝ x y, z ∈ frontier U := by
  by_contra hcon
  push Not at hcon
  have hcover : segment ℝ x y ⊆ interior U ∪ interior Uᶜ := by
    intro z hz
    have hzf := hcon z hz
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hzf
    rcases hzf with h | h
    · right
      rwa [interior_compl, mem_compl_iff]
    · exact Or.inl h
  have hxi : x ∈ interior U := by
    have := hcon x (left_mem_segment ℝ x y)
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at this
    exact this.resolve_left (not_not.2 (subset_closure hx))
  have hyi : y ∈ interior Uᶜ := by
    have := hcon y (right_mem_segment ℝ x y)
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at this
    rcases this with h | h
    · rwa [interior_compl, mem_compl_iff]
    · exact absurd (interior_subset h) hy
  obtain ⟨z, -, hzU, hzV⟩ := (convex_segment x y).isPreconnected _ _ isOpen_interior
    isOpen_interior hcover ⟨x, left_mem_segment ℝ x y, hxi⟩ ⟨y, right_mem_segment ℝ x y, hyi⟩
  exact interior_subset hzV (interior_subset hzU)

variable [PseudoMetricSpace Y]

/-- **Gluing.** If `f` and `g` are `L`-Lipschitz and agree on `frontier U`, then the function
equal to `g` on `U` and to `f` elsewhere is `L`-Lipschitz. -/
theorem LipschitzWith.piecewise_of_eqOn_frontier {U : Set X} [DecidablePred (· ∈ U)]
    {f g : X → Y} {L : ℝ≥0} (hf : LipschitzWith L f) (hg : LipschitzWith L g)
    (hfg : EqOn f g (frontier U)) : LipschitzWith L (U.piecewise g f) := by
  -- the mixed case: `x ∈ U`, `y ∉ U`
  have key : ∀ x y, x ∈ U → y ∉ U → dist (g x) (f y) ≤ L * dist x y := by
    intro x y hx hy
    obtain ⟨z, hzs, hzf⟩ := exists_mem_segment_frontier hx hy
    calc dist (g x) (f y) ≤ dist (g x) (g z) + dist (g z) (f y) := dist_triangle _ _ _
      _ = dist (g x) (g z) + dist (f z) (f y) := by rw [hfg hzf]
      _ ≤ L * dist x z + L * dist z y := add_le_add (hg.dist_le_mul _ _) (hf.dist_le_mul _ _)
      _ = L * dist x y := by rw [← mul_add, dist_add_dist_of_mem_segment hzs]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simpa [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy] using
      hg.dist_le_mul x y
  · simpa [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_notMem _ _ _ hy] using
      key x y hx hy
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hy, dist_comm,
      dist_comm x]
    exact key y x hy hx
  · simpa [Set.piecewise_eq_of_notMem _ _ _ hx, Set.piecewise_eq_of_notMem _ _ _ hy] using
      hf.dist_le_mul x y

end Gluing

section Glue

variable {X Y ι : Type*} [NormedAddCommGroup Y]

/-- Replace `f` by `g i` on the sets `R i`, `i ∈ s` (meant to be pairwise disjoint). -/
def glue (s : Finset ι) (R : ι → Set X) (f : X → Y) (g : ι → X → Y) : X → Y :=
  fun x => f x + ∑ i ∈ s, (R i).indicator (fun x => g i x - f x) x

variable {s : Finset ι} {R : ι → Set X} {f : X → Y} {g : ι → X → Y}

lemma glue_apply_of_forall_notMem {x : X} (hx : ∀ i ∈ s, x ∉ R i) : glue s R f g x = f x := by
  simp only [glue, add_eq_left]
  exact Finset.sum_eq_zero fun i hi => indicator_of_notMem (hx i hi) _

lemma glue_apply_of_mem (hR : (s : Set ι).PairwiseDisjoint R) {i : ι} (hi : i ∈ s) {x : X}
    (hx : x ∈ R i) : glue s R f g x = g i x := by
  simp only [glue]
  rw [Finset.sum_eq_single_of_mem i hi fun l hl hli => indicator_of_notMem
    (fun hxl => Set.disjoint_left.1 (hR hl hi hli) hxl hx) _, indicator_of_mem hx]
  abel

/-- Near a point of an open `R i`, the glued function is `g i`. -/
lemma glue_eventuallyEq [TopologicalSpace X] (hR : (s : Set ι).PairwiseDisjoint R) {i : ι}
    (hi : i ∈ s) (hRo : IsOpen (R i)) {x : X} (hx : x ∈ R i) : glue s R f g =ᶠ[𝓝 x] g i :=
  Filter.eventually_of_mem (hRo.mem_nhds hx) fun _ hy => glue_apply_of_mem hR hi hy

/-- **Gluing finitely many pieces.** If `f` and all `g i` are `L`-Lipschitz, the `R i` are
pairwise disjoint and open, and `g i = f` on `frontier (R i)`, then `glue s R f g` is
`L`-Lipschitz. -/
theorem lipschitzWith_glue [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hR : (s : Set ι).PairwiseDisjoint R) (hRo : ∀ i ∈ s, IsOpen (R i)) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hg : ∀ i ∈ s, LipschitzWith L (g i))
    (hfg : ∀ i ∈ s, EqOn f (g i) (frontier (R i))) : LipschitzWith L (glue s R f g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : glue ∅ R f g = f := by funext x; simp [glue]
    rwa [this]
  | insert a s ha ih =>
    have hR' : (s : Set ι).PairwiseDisjoint R :=
      hR.subset (by simp only [Finset.coe_insert]; exact subset_insert _ _)
    have hsub : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have ih' := ih hR' (fun i hi => hRo i (hsub i hi)) (fun i hi => hg i (hsub i hi))
      (fun i hi => hfg i (hsub i hi))
    have hamem : a ∈ insert a s := Finset.mem_insert_self a s
    -- the points of `R a` and of its closure lie in no `R i`, `i ∈ s`
    have hdisj : ∀ i ∈ s, Disjoint (closure (R a)) (R i) := fun i hi =>
      (Disjoint.closure_left (hR hamem (hsub i hi) (fun h => ha (h ▸ hi)))
        (hRo i (hsub i hi)))
    have heq : glue (insert a s) R f g = (R a).piecewise (g a) (glue s R f g) := by
      funext x
      by_cases hx : x ∈ R a
      · rw [Set.piecewise_eq_of_mem _ _ _ hx, glue_apply_of_mem hR hamem hx]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        simp only [glue, Finset.sum_insert ha, indicator_of_notMem hx, zero_add]
    rw [heq]
    refine LipschitzWith.piecewise_of_eqOn_frontier ih' (hg a hamem) fun z hz => ?_
    rw [glue_apply_of_forall_notMem fun i hi hzi =>
      Set.disjoint_left.1 (hdisj i hi) (frontier_subset_closure hz) hzi]
    exact hfg a hamem hz

end Glue

end Rigidity.Laminate
