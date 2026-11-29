/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.LaminateKorn

/-!
# Korn's inequality and geometric rigidity fail for `p = ∞`

Smooth versions of Lemmas `lemmaconstrlinftyKorn` and `lemmaconstrlinfty` (Section 4 of the
notes): for `n ≥ 2` there are `C^∞` maps `ℝⁿ → ℝⁿ` whose strain `sym Du` (resp. distance
`dist(Dv, SO(n))`) is uniformly small on `ℝⁿ`, while `Du` (resp. `Dv`) is far from every constant
matrix somewhere in the unit cube `Q = (0,1)ⁿ`.

## Construction

The notes use a truncated linear spiral `(M ∧ log(1/|x|))_+ Jx` and a logarithmic spiral, which
are only Lipschitz. Here the singular profile `log(1/|x|)` is replaced by the smooth profile
`ℓ(x) = t (log(|x - c|² + δ) - s)` (`logProf`), `c = (1/2, …, 1/2)` the center of `Q` (`ctr`),
whose derivative `Dℓ(x) = 2t (x - c)/(|x - c|² + δ)` (`dProf`) satisfies
`|x - c| |Dℓ(x)| ≤ 2|t|`, while `ℓ(c) - ℓ(c + e_p/4) = -t log(1 + 1/(16δ))` is as large as we
like for `δ → 0`. No cut-off is needed.

Rotations act in the plane `(e_p, e_q)`, `p ≠ q`: `P` is the orthogonal projection on that plane
(`pM`, `pL`), `J` (`jM`, `jL`) maps `e_p ↦ e_q ↦ -e_p`, and `R(θ) = Id + (cos θ - 1) P + sin θ J`
(`rotM`, `rotL`). From `P² = P`, `PJ = JP = J`, `J² = -P` one gets `R(a) R(b) = R(a + b)` and
`R(θ)ᵀ = R(-θ)`, hence `R(θ)` is orthogonal with `det R(θ) = (det R(θ/2))² ≥ 0`, i.e.
`R(θ) ∈ SO(n)` (`rotM_mem_SO`).

* **Korn** (`exists_smooth_korn_Linfty_counterexample`): `u(x) = ℓ(x) J(x - c)` with
  `t = -1/2`, `s = 0` (`kornMap`). Then `Du = ℓ J + J(x - c) ⊗ Dℓ`; the first term is skew, so
  `|sym Du| ≤ |J(x - c)| |Dℓ| ≤ 1` on all of `ℝⁿ`. With `δ = e^{-2K}`, `ℓ(c) = K` and
  `ℓ(c + e_p/4) ≤ 15/2`, so `|Du(c) - Du(c + e_p/4)| ≥ K - 17/2`, and by the triangle inequality
  `|Du - A| > C` at one of the two points, for every matrix `A`.
* **Geometric rigidity** (`exists_smooth_fjm_Linfty_counterexample`):
  `v(x) = c + R(φ(x)) (x - c)` with `φ = ℓ`, `t = -1/(2k)`, `s = log δ` (`fjmMap`), so
  `φ(c) = 0`. Then `Dv = R(φ) + J R(φ)(x - c) ⊗ Dφ`, hence `dist(Dv, SO(n)) ≤ |Dv - R(φ)| ≤ 1/k`
  on all of `ℝⁿ`. With `δ = 1/(16 (e^{2kπ} - 1))` one has `φ(c + e_p/4) = -π`, so
  `Dv(c) = Id` and `Dv(c + e_p/4) = Id - 2P + O(1/k)`, and `|2P| = 2√2 > 2 + 1/k`: for every
  matrix `A`, `|Dv - A| ≥ 1` at one of the two points.

## Main results

* `exists_smooth_korn_Linfty_counterexample`: for `n ≥ 2` and every `C` there is
  `u ∈ C^∞(ℝⁿ; ℝⁿ)` with `|sym Du| ≤ 1` on `ℝⁿ` and, for every matrix `A`, `|Du(x) - A| > C` at
  some `x ∈ Q`;
* `exists_smooth_fjm_Linfty_counterexample`: for `n ≥ 2` and every `ε > 0` there is
  `v ∈ C^∞(ℝⁿ; ℝⁿ)` with `dist(Dv, SO(n)) ≤ ε` on `ℝⁿ` and, for every matrix `A`,
  `|Dv(x) - A| ≥ 1` at some `x ∈ Q`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open scoped ContDiff

noncomputable section

namespace Rigidity.Linfty

open Rigidity.Laminate Rigidity.CofDist

variable {n : ℕ} {p q : Fin n}

/-! ### Rotations in a coordinate plane -/

/-- The orthogonal projection onto the plane spanned by `e_p`, `e_q`. -/
def pM (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.single p p 1 + Matrix.single q q 1

/-- The infinitesimal rotation in the plane `(e_p, e_q)`: `e_p ↦ e_q`, `e_q ↦ -e_p`. -/
def jM (p q : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.single q p 1 - Matrix.single p q 1

/-- The rotation by the angle `θ` in the plane `(e_p, e_q)`, the identity on its orthogonal
complement: `R(θ) = Id + (cos θ - 1) P + sin θ J`. -/
def rotM (p q : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos θ - 1) • pM p q + Real.sin θ • jM p q

section
variable (hpq : p ≠ q)
include hpq

lemma pM_mul_pM : pM p q * pM p q = pM p q := by
  simp [pM, add_mul, mul_add, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hpq,
    hpq.symm]
lemma pM_mul_jM : pM p q * jM p q = jM p q := by
  simp [pM, jM, add_mul, mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, hpq, hpq.symm]
lemma jM_mul_pM : jM p q * pM p q = jM p q := by
  simp [pM, jM, mul_add, sub_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, hpq, hpq.symm]
  abel
lemma jM_mul_jM : jM p q * jM p q = -pM p q := by
  simp [pM, jM, sub_mul, mul_sub, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne, hpq, hpq.symm]
  abel

/-- `R(a) R(b) = R(a + b)`. -/
lemma rotM_mul (a b : ℝ) : rotM p q a * rotM p q b = rotM p q (a + b) := by
  simp only [rotM, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, pM_mul_pM hpq,
    pM_mul_jM hpq, jM_mul_pM hpq, jM_mul_jM hpq, Real.cos_add, Real.sin_add]
  module

lemma jM_mul_rotM (θ : ℝ) :
    jM p q * rotM p q θ = (-Real.sin θ) • pM p q + Real.cos θ • jM p q := by
  simp only [rotM, mul_add, mul_one, Matrix.mul_smul, jM_mul_pM hpq, jM_mul_jM hpq]
  module

lemma pM_entry_left : pM p q p p = 1 := by simp [pM, hpq.symm]
lemma pM_entry_right : pM p q q q = 1 := by simp [pM, hpq]
lemma jM_entry : jM p q q p = 1 := by simp [jM, hpq, hpq.symm]

end

lemma pM_transpose : (pM p q).transpose = pM p q := by
  simp [pM, Matrix.transpose_single]
lemma jM_transpose : (jM p q).transpose = -jM p q := by
  simp [jM, Matrix.transpose_single]

lemma rotM_transpose (θ : ℝ) : (rotM p q θ).transpose = rotM p q (-θ) := by
  simp [rotM, pM_transpose, jM_transpose, Real.cos_neg, Real.sin_neg]

lemma rotM_zero : rotM p q 0 = 1 := by simp [rotM]

/-- `R(θ) ∈ SO(n)`: `R(θ) R(θ)ᵀ = R(θ) R(-θ) = Id`, and `det R(θ) = (det R(θ/2))² ≥ 0`. -/
lemma rotM_mem_SO (hpq : p ≠ q) (θ : ℝ) :
    rotM p q θ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have horth : rotM p q θ * (rotM p q θ).transpose = 1 := by
    rw [rotM_transpose, rotM_mul hpq, add_neg_cancel, rotM_zero]
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 horth, ?_⟩
  have h1 : (rotM p q θ).det * (rotM p q θ).det = 1 := by
    have := congrArg Matrix.det horth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have h2 : 0 ≤ (rotM p q θ).det := by
    rw [show θ = θ / 2 + θ / 2 by ring, ← rotM_mul hpq, Matrix.det_mul]
    exact mul_self_nonneg _
  nlinarith

/-- `|P| ≥ √2` (in fact `= √2`). -/
lemma sqrt_two_le_mfrob_pM (hpq : p ≠ q) : √2 ≤ mfrob (pM p q) := by
  refine Real.sqrt_le_sqrt ?_
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, pM p q i j ^ 2 :=
    fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine le_trans ?_ (Finset.add_le_sum hnn (Finset.mem_univ p) (Finset.mem_univ q) hpq)
  have h1 := Finset.single_le_sum (f := fun j => pM p q p j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ p)
  have h2 := Finset.single_le_sum (f := fun j => pM p q q j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ q)
  simp only [pM_entry_left hpq, pM_entry_right hpq] at h1 h2
  norm_num at h1 h2 ⊢
  linarith

/-! ### Linear maps -/

/-- The projection `P` as a linear map. -/
def pL (p q : Fin n) : E n →L[ℝ] E n := matL (pM p q)
/-- The infinitesimal rotation `J` as a linear map. -/
def jL (p q : Fin n) : E n →L[ℝ] E n := matL (jM p q)
/-- The rotation `R(θ)` as a linear map. -/
def rotL (p q : Fin n) (θ : ℝ) : E n →L[ℝ] E n := matL (rotM p q θ)

lemma matL_one : matL (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext v i; simp [matL_apply, Matrix.one_apply]

lemma matL_neg (M : Matrix (Fin n) (Fin n) ℝ) : matL (-M) = -matL M := by
  ext v i; simp

lemma toMat_add (X Y : E n →L[ℝ] E n) : toMat (X + Y) = toMat X + toMat Y := by
  ext i j; rfl

lemma rotL_apply (θ : ℝ) (y : E n) :
    rotL p q θ y = y + (Real.cos θ - 1) • pL p q y + Real.sin θ • jL p q y := by
  simp [rotL, rotM, pL, jL, matL_add, matL_smul, matL_one]

lemma isRotation_rotL (hpq : p ≠ q) (θ : ℝ) : IsRotation (rotL p q θ) :=
  (isRotation_matL_iff _).2 (rotM_mem_SO hpq θ)

/-- `J R(θ) = -sin θ P + cos θ J`, the derivative of `R` at `θ`. -/
lemma jL_rotL (hpq : p ≠ q) (θ : ℝ) (y : E n) :
    jL p q (rotL p q θ y) = (-Real.sin θ) • pL p q y + Real.cos θ • jL p q y := by
  have := congrArg (fun M => matL M y) (jM_mul_rotM hpq θ)
  simpa [matL_mul, matL_add, matL_smul, matL_neg, pL, jL, rotL] using this

/-- `|P y| ≤ |y|`, from `P = (Id - R(π))/2`. -/
lemma norm_pL_le (hpq : p ≠ q) (y : E n) : ‖pL p q y‖ ≤ ‖y‖ := by
  have h : pL p q y = (1 / 2 : ℝ) • (y - rotL p q Real.pi y) := by
    rw [rotL_apply]; simp; module
  rw [h, norm_smul]
  have := norm_sub_le y (rotL p q Real.pi y)
  rw [(isRotation_rotL hpq _).1 y] at this
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith

/-- `|J y| ≤ |y|`, from `J = R(π/2) P`. -/
lemma norm_jL_le (hpq : p ≠ q) (y : E n) : ‖jL p q y‖ ≤ ‖y‖ := by
  have h : jL p q y = rotL p q (Real.pi / 2) (pL p q y) := by
    have := congrArg (fun M => matL M y) (jM_mul_rotM hpq (Real.pi / 2))
    rw [rotL_apply]
    simp [pL, jL, ← ContinuousLinearMap.comp_apply, ← matL_mul, pM_mul_pM hpq, jM_mul_pM hpq]
  rw [h, (isRotation_rotL hpq _).1]
  exact norm_pL_le hpq y

/-- The Frobenius norm of the rank-one map `z ↦ a ⟨y, z⟩ w` is `|a| |y| |w|`. -/
lemma fnorm_smulRight_innerSL (a : ℝ) (y w : E n) :
    fnorm ((a • innerSL ℝ y).smulRight w) = |a| * ‖y‖ * ‖w‖ := by
  rw [← Real.sqrt_sq (fnorm_nonneg _), fnorm_sq,
    ← Real.sqrt_sq (by positivity : 0 ≤ |a| * ‖y‖ * ‖w‖)]
  congr 1
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, norm_smul, Real.norm_eq_abs,
    smul_eq_mul]
  rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow, sq_abs]

/-! ### The logarithmic profile -/

/-- The logarithmic profile `ℓ(x) = t (log(|x - c|² + δ) - s)`. -/
def logProf (c : E n) (δ t s : ℝ) (x : E n) : ℝ := t * (Real.log (‖x - c‖ ^ 2 + δ) - s)

variable {c : E n} {δ : ℝ}

lemma contDiff_logProf (hδ : 0 < δ) (t s : ℝ) : ContDiff ℝ ∞ (logProf c δ t s) := by
  unfold logProf
  refine contDiff_const.mul (ContDiff.sub ?_ contDiff_const)
  refine ContDiff.log ?_ fun x => by positivity
  exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const

/-- The derivative of the profile, `Dℓ(x) = 2t (x - c)/(|x - c|² + δ)`. -/
def dProf (c : E n) (δ t : ℝ) (x : E n) : StrongDual ℝ (E n) :=
  (2 * t / (‖x - c‖ ^ 2 + δ)) • innerSL ℝ (x - c)

lemma hasFDerivAt_logProf (hδ : 0 < δ) (t s : ℝ) (x : E n) :
    HasFDerivAt (logProf c δ t s) (dProf c δ t x) x := by
  have h1 : HasFDerivAt (fun y : E n => ‖y - c‖ ^ 2 + δ)
      (2 • (innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ (E n))) x :=
    ((hasFDerivAt_id x).sub_const c).norm_sq.add_const δ
  have h2 := ((h1.log (by positivity)).sub_const s).const_mul t
  refine h2.congr_fderiv ?_
  ext z
  simp only [dProf, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
  simp
  field_simp

lemma dProf_center (t : ℝ) : dProf c δ t c = 0 := by simp [dProf]

/-- The rank-one term `Dℓ(x) ⊗ w` has Frobenius norm at most `2|t|` if `|w| ≤ |x - c|`. -/
lemma fnorm_smulRight_dProf_le (hδ : 0 < δ) (t : ℝ) (x : E n) {w : E n}
    (hw : ‖w‖ ≤ ‖x - c‖) : fnorm ((dProf c δ t x).smulRight w) ≤ 2 * |t| := by
  have hd : 0 < ‖x - c‖ ^ 2 + δ := by positivity
  rw [dProf, fnorm_smulRight_innerSL, abs_div, abs_mul, abs_of_pos hd, abs_two]
  have h1 : ‖x - c‖ * ‖w‖ ≤ ‖x - c‖ ^ 2 + δ := by
    nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg (x - c))]
  calc 2 * |t| / (‖x - c‖ ^ 2 + δ) * ‖x - c‖ * ‖w‖
      = 2 * |t| * (‖x - c‖ * ‖w‖ / (‖x - c‖ ^ 2 + δ)) := by ring
    _ ≤ 2 * |t| * 1 := by
        gcongr
        exact (div_le_one hd).2 h1
    _ = 2 * |t| := mul_one _

/-! ### The two maps -/

/-- The counterexample to Korn: `u(x) = ℓ(x) J (x - c)`, `ℓ(x) = -(1/2) log(|x - c|² + δ)`. -/
def kornMap (p q : Fin n) (c : E n) (δ : ℝ) (x : E n) : E n :=
  logProf c δ (-1 / 2) 0 x • jL p q (x - c)

lemma contDiff_kornMap (hδ : 0 < δ) : ContDiff ℝ ∞ (kornMap p q c δ) :=
  (contDiff_logProf hδ _ _).smul ((jL p q).contDiff.comp (contDiff_id.sub contDiff_const))

/-- `Du = ℓ J + J(x - c) ⊗ Dℓ`. -/
lemma hasFDerivAt_kornMap (hδ : 0 < δ) (x : E n) :
    HasFDerivAt (kornMap p q c δ)
      (logProf c δ (-1 / 2) 0 x • jL p q +
        (dProf c δ (-1 / 2) x).smulRight (jL p q (x - c))) x := by
  have hJ : HasFDerivAt (fun y => jL p q (y - c))
      ((jL p q).comp (ContinuousLinearMap.id ℝ (E n))) x :=
    (jL p q).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  exact (hasFDerivAt_logProf hδ _ _ x).smul hJ

/-- The counterexample to geometric rigidity: `v(x) = c + R(φ(x)) (x - c)`, with `R(θ)` the rotation
by `θ` in the plane `(e_p, e_q)` and `φ(x) = -(1/(2k)) (log(|x - c|² + δ) - log δ)`. -/
def fjmMap (p q : Fin n) (c : E n) (δ k : ℝ) (x : E n) : E n :=
  x + (Real.cos (logProf c δ (-1 / (2 * k)) (Real.log δ) x) - 1) • pL p q (x - c) +
    Real.sin (logProf c δ (-1 / (2 * k)) (Real.log δ) x) • jL p q (x - c)

lemma contDiff_fjmMap (hδ : 0 < δ) (k : ℝ) : ContDiff ℝ ∞ (fjmMap p q c δ k) := by
  have hφ := contDiff_logProf (c := c) hδ (-1 / (2 * k)) (Real.log δ)
  have hy : ContDiff ℝ ∞ fun x : E n => x - c := contDiff_id.sub contDiff_const
  exact (contDiff_id.add (((Real.contDiff_cos.comp hφ).sub contDiff_const).smul
    ((pL p q).contDiff.comp hy))).add ((Real.contDiff_sin.comp hφ).smul ((jL p q).contDiff.comp hy))

/-- `Dv = R(φ) + J R(φ)(x - c) ⊗ Dφ`. -/
lemma hasFDerivAt_fjmMap (hpq : p ≠ q) (hδ : 0 < δ) (k : ℝ) (x : E n) :
    HasFDerivAt (fjmMap p q c δ k)
      (rotL p q (logProf c δ (-1 / (2 * k)) (Real.log δ) x) +
        (dProf c δ (-1 / (2 * k)) x).smulRight
          (jL p q (rotL p q (logProf c δ (-1 / (2 * k)) (Real.log δ) x) (x - c)))) x := by
  set φ := logProf c δ (-1 / (2 * k)) (Real.log δ)
  have hφ : HasFDerivAt φ (dProf c δ (-1 / (2 * k)) x) x := hasFDerivAt_logProf hδ _ _ x
  have hy := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have hP := (pL p q).hasFDerivAt.comp x hy
  have hJ := (jL p q).hasFDerivAt.comp x hy
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).add ((hφ.cos.sub_const 1).smul hP)).add (hφ.sin.smul hJ)
  refine h.congr_fderiv ?_
  ext1 z
  rw [jL_rotL hpq]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, rotL_apply, Function.comp_apply, id]
  module

/-! ### Points of the unit cube -/

/-- The center `(1/2, …, 1/2)` of the unit cube. -/
def ctr (n : ℕ) : E n := WithLp.toLp 2 fun _ => 1 / 2

lemma ctr_mem : ctr n ∈ box (0 : Fin n → ℝ) 1 := fun i => by
  simp only [ctr, PiLp.toLp_apply, Pi.zero_apply, Pi.one_apply]; norm_num

/-- The point `c + e_p/4` lies in the unit cube. -/
lemma ctr_add_mem (p : Fin n) :
    ctr n + EuclideanSpace.single p (1 / 4 : ℝ) ∈ box (0 : Fin n → ℝ) 1 := fun i => by
  by_cases h : i = p <;> simp [ctr, h] <;> norm_num

lemma norm_ctr_add_sub (p : Fin n) :
    ‖ctr n + EuclideanSpace.single p (1 / 4 : ℝ) - ctr n‖ = 1 / 4 := by
  rw [add_sub_cancel_left]; simp

/-- Reverse triangle inequality for the Frobenius norm. -/
lemma mfrob_sub_ge (X Y : Matrix (Fin n) (Fin n) ℝ) : mfrob X - mfrob Y ≤ mfrob (X - Y) := by
  have := mfrob_add_le (X - Y) Y
  rw [sub_add_cancel] at this
  linarith

/-- `|X - Y| ≤ |X - A| + |Y - A|`. -/
lemma mfrob_sub_le_add (X Y A : Matrix (Fin n) (Fin n) ℝ) :
    mfrob (X - Y) ≤ mfrob (X - A) + mfrob (Y - A) := by
  have := mfrob_sub_le (X - A) (Y - A)
  rwa [sub_sub_sub_cancel_right] at this

/-! ### Korn's inequality fails for `p = ∞` -/

/-- **Korn's inequality fails for `p = ∞`** (Lemma `lemmaconstrlinftyKorn` of the notes, smooth
version): for `n ≥ 2` and every `C` there is a smooth map `u : ℝⁿ → ℝⁿ` with `|sym Du| ≤ 1` on
`ℝⁿ` such that for every matrix `A` one has `|Du(x) - A| > C` at some point `x` of
`Q = (0,1)ⁿ`. -/
theorem exists_smooth_korn_Linfty_counterexample (hn : 2 ≤ n) (C : ℝ) :
    ∃ u : E n → E n, ContDiff ℝ ∞ u ∧ (∀ x, mfrob (msym (toMat (fderiv ℝ u x))) ≤ 1) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, ∃ x ∈ box (0 : Fin n → ℝ) 1,
        C < mfrob (toMat (fderiv ℝ u x) - A) := by
  set p : Fin n := ⟨0, by omega⟩
  set q : Fin n := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  set K : ℝ := 2 * max C 0 + 9
  set δ : ℝ := Real.exp (-2 * K)
  have hδ : 0 < δ := Real.exp_pos _
  set c := ctr n
  set u := kornMap p q c δ
  set ℓ := logProf c δ (-1 / 2) 0
  have hDu : ∀ x, toMat (fderiv ℝ u x) =
      ℓ x • jM p q + toMat ((dProf c δ (-1 / 2) x).smulRight (jL p q (x - c))) := fun x => by
    rw [(hasFDerivAt_kornMap hδ x).fderiv, toMat_add, toMat_smul, jL, toMat_matL]
  have hE : ∀ x, fnorm ((dProf c δ (-1 / 2) x).smulRight (jL p q (x - c))) ≤ 1 := fun x => by
    refine (fnorm_smulRight_dProf_le hδ _ x (norm_jL_le hpq _)).trans ?_
    norm_num
  refine ⟨u, contDiff_kornMap hδ, fun x => ?_, fun A => ?_⟩
  · have h0 : msym (ℓ x • jM p q) = 0 := by
      rw [msym, Matrix.transpose_smul, jM_transpose, smul_neg, add_neg_cancel, smul_zero]
    rw [hDu, msym_add, h0, zero_add]
    exact (mfrob_msym_le_mfrob _).trans ((mfrob_toMat _).trans_le (hE x))
  · set x₂ := c + EuclideanSpace.single p (1 / 4 : ℝ)
    by_contra! hA
    have hdiff := (mfrob_sub_le_add (toMat (fderiv ℝ u c)) (toMat (fderiv ℝ u x₂)) A).trans
      (add_le_add (hA c ctr_mem) (hA x₂ (ctr_add_mem p)))
    have hc : ℓ c = K := by
      have : ‖c - c‖ ^ 2 + δ = δ := by simp
      simp only [ℓ, logProf, this, δ, Real.log_exp]; ring
    have h2 : ℓ x₂ ≤ 15 / 2 := by
      simp only [ℓ, logProf, x₂, c, norm_ctr_add_sub]
      have h1 : Real.log (1 / 16) ≤ Real.log ((1 / 4) ^ 2 + δ) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h3 : Real.log (1 / 16) = -Real.log 16 := by rw [one_div, Real.log_inv]
      have h4 : Real.log 16 ≤ 16 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hJ : 1 ≤ mfrob (jM p q) := by
      simpa [jM_entry hpq] using abs_apply_le_mfrob (jM p q) q p
    have hlow : (ℓ c - ℓ x₂) - 1 ≤
        mfrob (toMat (fderiv ℝ u c) - toMat (fderiv ℝ u x₂)) := by
      rw [hDu, hDu, dProf_center]
      have e : ℓ c • jM p q + toMat ((0 : StrongDual ℝ (E n)).smulRight (jL p q (c - c))) -
          (ℓ x₂ • jM p q + toMat ((dProf c δ (-1 / 2) x₂).smulRight (jL p q (x₂ - c)))) =
          (ℓ c - ℓ x₂) • jM p q - toMat ((dProf c δ (-1 / 2) x₂).smulRight (jL p q (x₂ - c))) := by
        simp only [ContinuousLinearMap.zero_smulRight]
        rw [show toMat (0 : E n →L[ℝ] E n) = 0 from rfl]
        module
      rw [e]
      refine le_trans ?_ (mfrob_sub_ge _ _)
      rw [mfrob_smul, mfrob_toMat]
      have := hE x₂
      have := mul_le_mul_of_nonneg_left hJ (abs_nonneg (ℓ c - ℓ x₂))
      linarith [le_abs_self (ℓ c - ℓ x₂)]
    have : max C 0 ≥ C := le_max_left _ _
    linarith

/-! ### Geometric rigidity fails for `p = ∞` -/

/-- **Geometric rigidity fails for `p = ∞`** (Lemma `lemmaconstrlinfty` of the notes, smooth
version): for `n ≥ 2` and every `ε > 0` there is a smooth map `v : ℝⁿ → ℝⁿ` with
`dist(Dv, SO(n)) ≤ ε` on `ℝⁿ` such that for every matrix `A` one has `|Dv(x) - A| ≥ 1` at some
point `x` of `Q = (0,1)ⁿ`. -/
theorem exists_smooth_fjm_Linfty_counterexample (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E n → E n, ContDiff ℝ ∞ v ∧ (∀ x, distSO (fderiv ℝ v x) ≤ ε) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, ∃ x ∈ box (0 : Fin n → ℝ) 1,
        1 ≤ mfrob (toMat (fderiv ℝ v x) - A) := by
  set p : Fin n := ⟨0, by omega⟩
  set q : Fin n := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  set k : ℝ := max (1 / ε) 4
  have hk4 : 4 ≤ k := le_max_right _ _
  have hk0 : 0 < k := by linarith
  have hkε : 1 / k ≤ ε := by
    rw [div_le_iff₀ hk0]
    have := le_max_left (1 / ε) 4
    rw [div_le_iff₀ hε] at this
    linarith
  have hexp : 1 < Real.exp (2 * k * Real.pi) :=
    Real.one_lt_exp_iff.2 (by positivity)
  set δ : ℝ := 1 / (16 * (Real.exp (2 * k * Real.pi) - 1))
  have hδ : 0 < δ := by
    have : 0 < Real.exp (2 * k * Real.pi) - 1 := by linarith
    positivity
  set c := ctr n
  set t : ℝ := -1 / (2 * k)
  set v := fjmMap p q c δ k
  set φ := logProf c δ t (Real.log δ)
  set Er : E n → (E n →L[ℝ] E n) := fun x =>
    (dProf c δ t x).smulRight (jL p q (rotL p q (φ x) (x - c)))
  have hDv : ∀ x, fderiv ℝ v x = rotL p q (φ x) + Er x := fun x =>
    (hasFDerivAt_fjmMap hpq hδ k x).fderiv
  have hE : ∀ x, fnorm (Er x) ≤ 1 / k := fun x => by
    refine (fnorm_smulRight_dProf_le hδ t x ?_).trans (le_of_eq ?_)
    · exact (norm_jL_le hpq _).trans_eq ((isRotation_rotL hpq _).1 _)
    · rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 2 * k)]
      field_simp
  refine ⟨v, contDiff_fjmMap hδ k, fun x => ?_, fun A => ?_⟩
  · refine (distSO_le _ (isRotation_rotL hpq (φ x))).trans ?_
    rw [hDv, add_sub_cancel_left]
    exact (hE x).trans hkε
  · set x₂ := c + EuclideanSpace.single p (1 / 4 : ℝ)
    by_contra! hA
    have hdiff := (mfrob_sub_le_add (toMat (fderiv ℝ v c)) (toMat (fderiv ℝ v x₂)) A).trans_lt
      (add_lt_add (hA c ctr_mem) (hA x₂ (ctr_add_mem p)))
    have hc : φ c = 0 := by simp [φ, logProf]
    have h2 : φ x₂ = -Real.pi := by
      simp only [φ, logProf, x₂, c, norm_ctr_add_sub]
      have e : (1 / 4 : ℝ) ^ 2 + δ = δ * Real.exp (2 * k * Real.pi) := by
        have key : δ * (Real.exp (2 * k * Real.pi) - 1) = 1 / 16 := by
          have : Real.exp (2 * k * Real.pi) - 1 ≠ 0 := by linarith
          simp only [δ]; field_simp
        linear_combination (-1 : ℝ) * key
      rw [e, Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [t]
      field_simp
      ring
    have hEc : Er c = 0 := by simp [Er, dProf_center]
    have e : toMat (fderiv ℝ v c) - toMat (fderiv ℝ v x₂) = (2 : ℝ) • pM p q - toMat (Er x₂) := by
      rw [hDv, hDv, hc, h2, hEc, add_zero, toMat_add, rotL, rotL, toMat_matL, toMat_matL]
      simp only [rotM, Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg, Real.cos_pi,
        Real.sin_pi]
      module
    rw [e] at hdiff
    have h3 := mfrob_sub_ge ((2 : ℝ) • pM p q) (toMat (Er x₂))
    rw [mfrob_smul, mfrob_toMat] at h3
    have h4 := sqrt_two_le_mfrob_pM hpq
    have h5 : (5 / 4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h6 := hE x₂
    have h7 : 1 / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk4
    norm_num at h3
    linarith

end Rigidity.Linfty
