/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CofDist

/-!
# Laminates: Frobenius norms of matrices and the Cayley rotation

* `mfrob A = (∑ᵢⱼ Aᵢⱼ²)^{1/2}` and `msym A = (A + Aᵀ)/2`, with the triangle inequality,
  submultiplicativity, `|sym A| ≤ |A|`, `|A| ≤ ∑ᵢⱼ |Aᵢⱼ|` (via `mfrob A = fnorm (matL A)`).
* **Linearization of `SO(n)`** (`distSO_one_add_smul_le`): for `t ≥ 0` and a linear map `X`,
  `dist(Id + t X, SO(n)) ≤ t |sym X| + (√n/2) t² |X|²`. The rotation is the Cayley transform
  `R = (1 + s W)(1 - s W)⁻¹` of the skew part `W` of `X`, `s = t/2`: `1 - s W` is invertible
  (`v · W v = 0`), `R ∈ SO(n)`, and with `J = (1 - s W)⁻¹` one has `R + 1 = 2 J` and
  `R - 1 - 2 s W = 2 s² W J W`, so `|R - 1 - 2 s W| ≤ 2 s² |W|² |J| ≤ 2 s² √n |W|²`.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open Matrix

noncomputable section

namespace Rigidity.Laminate

open Rigidity.CofDist

variable {n : ℕ}

/-! ### The Frobenius norm -/

/-- The Frobenius norm of a square matrix. -/
def mfrob (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := √(∑ i, ∑ j, A i j ^ 2)

/-- The symmetric part `(A + Aᵀ)/2`. -/
def msym (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A + A.transpose)

lemma mfrob_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mfrob A := Real.sqrt_nonneg _

lemma mfrob_eq_fnorm (A : Matrix (Fin n) (Fin n) ℝ) : mfrob A = fnorm (matL A) :=
  (fnorm_matL A).symm

lemma mfrob_toMat (X : E n →L[ℝ] E n) : mfrob (toMat X) = fnorm X := by
  rw [mfrob_eq_fnorm, matL_toMat]

lemma mfrob_add_le (A B : Matrix (Fin n) (Fin n) ℝ) : mfrob (A + B) ≤ mfrob A + mfrob B := by
  rw [mfrob_eq_fnorm, mfrob_eq_fnorm, mfrob_eq_fnorm, matL_add]
  exact fnorm_add_le _ _

lemma mfrob_sub_le (A B : Matrix (Fin n) (Fin n) ℝ) : mfrob (A - B) ≤ mfrob A + mfrob B := by
  rw [mfrob_eq_fnorm, mfrob_eq_fnorm, mfrob_eq_fnorm, matL_sub]
  exact fnorm_sub_le _ _

lemma mfrob_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : mfrob (c • A) = |c| * mfrob A := by
  rw [mfrob_eq_fnorm, mfrob_eq_fnorm, matL_smul, fnorm_smul]

lemma mfrob_transpose (A : Matrix (Fin n) (Fin n) ℝ) : mfrob A.transpose = mfrob A := by
  simp only [mfrob, transpose_apply]
  rw [Finset.sum_comm]

lemma mfrob_neg (A : Matrix (Fin n) (Fin n) ℝ) : mfrob (-A) = mfrob A := by
  simp [mfrob]

lemma msym_add (A B : Matrix (Fin n) (Fin n) ℝ) : msym (A + B) = msym A + msym B := by
  simp only [msym, transpose_add]
  module

lemma mfrob_msym_le_mfrob (A : Matrix (Fin n) (Fin n) ℝ) : mfrob (msym A) ≤ mfrob A := by
  rw [msym, mfrob_smul]
  have := mfrob_add_le A A.transpose
  rw [mfrob_transpose] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma abs_apply_le_mfrob (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : |A i j| ≤ mfrob A := by
  rw [mfrob, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc A i j ^ 2 ≤ ∑ j, A i j ^ 2 :=
        Finset.single_le_sum (f := fun j => A i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, A i j ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, A i j ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma mfrob_le_sum_abs (A : Matrix (Fin n) (Fin n) ℝ) : mfrob A ≤ ∑ i, ∑ j, |A i j| := by
  rw [mfrob, ← Real.sqrt_sq (by positivity : 0 ≤ ∑ i, ∑ j, |A i j|)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ∑ j, A i j ^ 2 = ∑ i, ∑ j, |A i j| ^ 2 := by simp
    _ ≤ ∑ i, (∑ j, |A i j|) ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => abs_nonneg _
    _ ≤ (∑ i, ∑ j, |A i j|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => abs_nonneg _

lemma matL_mul (A B : Matrix (Fin n) (Fin n) ℝ) : matL (A * B) = (matL A).comp (matL B) := by
  ext v i
  simp only [matL_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma mfrob_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) : mfrob (A * B) ≤ mfrob A * mfrob B := by
  rw [mfrob_eq_fnorm, mfrob_eq_fnorm, mfrob_eq_fnorm, matL_mul]
  exact fnorm_comp_le _ _

lemma mfrob_one : mfrob (1 : Matrix (Fin n) (Fin n) ℝ) = √n := by
  rw [mfrob_eq_fnorm, show matL (1 : Matrix (Fin n) (Fin n) ℝ) = 1 by
    rw [← toMat_matL (1 : Matrix (Fin n) (Fin n) ℝ)]
    · ext v i; simp [matL_apply, Matrix.one_apply]]
  exact fnorm_one

lemma mfrob_of_mem_SO {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin n) ℝ) : mfrob R = √n := by
  rw [mfrob_eq_fnorm]
  exact IsRotation.fnorm_eq ((isRotation_matL_iff R).2 hR)

/-! ### The Cayley transform of a skew matrix -/

section Cayley

variable {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.transpose = -W)
include hW

/-- `1 - s W` is invertible for skew `W`: `(1 - s W) v = 0` gives `|v|² = s v · W v = 0`. -/
lemma isUnit_det_one_sub_smul (s : ℝ) : IsUnit (1 - s • W).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hvW : v = s • (W *ᵥ v) := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at hv
    exact hv
  have hskew : v ⬝ᵥ (W *ᵥ v) = 0 := by
    have h1 : v ⬝ᵥ (W *ᵥ v) = (W.transpose *ᵥ v) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
    rw [hW, neg_mulVec, neg_dotProduct, dotProduct_comm] at h1
    rw [dotProduct_comm]
    linarith
  have hvv : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v = (s • (W *ᵥ v)) ⬝ᵥ v := by rw [← hvW]
      _ = s * ((W *ᵥ v) ⬝ᵥ v) := smul_dotProduct _ _ _
      _ = 0 := by rw [dotProduct_comm, hskew, mul_zero]
  exact hv0 (dotProduct_star_self_eq_zero.1 (by simpa using hvv))

/-- The Cayley transform `(1 + s W)(1 - s W)⁻¹`. -/
def cayley (W : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 + s • W) * (1 - s • W)⁻¹

lemma cayley_mem_SO (s : ℝ) : cayley W s ∈ specialOrthogonalGroup (Fin n) ℝ := by
  have hm := isUnit_det_one_sub_smul hW s
  have hp : IsUnit (1 + s • W).det := by
    simpa [sub_eq_add_neg, neg_smul] using isUnit_det_one_sub_smul hW (-s)
  have hT : (1 - s • W).transpose = 1 + s • W := by
    rw [transpose_sub, transpose_one, transpose_smul, hW, smul_neg, sub_neg_eq_add]
  have hT' : (1 + s • W).transpose = 1 - s • W := by
    rw [transpose_add, transpose_one, transpose_smul, hW, smul_neg, ← sub_eq_add_neg]
  have hcomm : (1 - s • W) * (1 + s • W) = (1 + s • W) * (1 - s • W) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · -- `R Rᵀ = (1 + sW)(1 - sW)⁻¹(1 + sW)⁻¹(1 - sW) = 1`
    rw [cayley, transpose_mul, transpose_nonsing_inv, hT, hT']
    have e : (1 - s • W)⁻¹ * (1 + s • W)⁻¹ = (1 + s • W)⁻¹ * (1 - s • W)⁻¹ := by
      rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hcomm]
    calc (1 + s • W) * (1 - s • W)⁻¹ * ((1 + s • W)⁻¹ * (1 - s • W))
        = (1 + s • W) * ((1 - s • W)⁻¹ * (1 + s • W)⁻¹) * (1 - s • W) := by
          simp only [Matrix.mul_assoc]
      _ = (1 + s • W) * ((1 + s • W)⁻¹ * (1 - s • W)⁻¹) * (1 - s • W) := by rw [e]
      _ = ((1 + s • W) * (1 + s • W)⁻¹) * ((1 - s • W)⁻¹ * (1 - s • W)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hp, nonsing_inv_mul _ hm, Matrix.one_mul]
  · -- `det R = det (1 + sW) / det (1 - sW)` and `det (1 - sW) = det (1 - sW)ᵀ = det (1 + sW)`
    rw [cayley, det_mul, det_nonsing_inv, ← det_transpose (1 - s • W), hT]
    exact Ring.mul_inverse_cancel _ hp

/-- `R + 1 = 2 (1 - s W)⁻¹` and `R - 1 - 2 s W = 2 s² W (1 - s W)⁻¹ W`. -/
lemma cayley_sub_one_sub (s : ℝ) :
    cayley W s - 1 - (2 * s) • W = (2 * s ^ 2) • (W * (1 - s • W)⁻¹ * W) := by
  have hm := isUnit_det_one_sub_smul hW s
  set J := (1 - s • W)⁻¹
  have hJ1 : (1 - s • W) * J = 1 := mul_nonsing_inv _ hm
  have hJ2 : J * (1 - s • W) = 1 := nonsing_inv_mul _ hm
  -- `W` commutes with `J`
  have hWJ : W * J = J * W := by
    calc W * J = J * (1 - s • W) * W * J := by rw [hJ2, Matrix.one_mul]
      _ = J * ((1 - s • W) * W) * J := by simp only [Matrix.mul_assoc]
      _ = J * (W * (1 - s • W)) * J := by
          congr 2
          noncomm_ring
      _ = J * W * ((1 - s • W) * J) := by simp only [Matrix.mul_assoc]
      _ = J * W := by rw [hJ1, Matrix.mul_one]
  have hJ : J = 1 + s • (W * J) := by
    calc J = (1 - s • W) * J + s • (W * J) := by
          rw [sub_mul, Matrix.one_mul, smul_mul_assoc]
          abel
      _ = 1 + s • (W * J) := by rw [hJ1]
  calc cayley W s - 1 - (2 * s) • W = (1 + s • W) * J - 1 - (2 * s) • W := rfl
    _ = (J - 1) + s • (W * J) - (2 * s) • W := by
        rw [add_mul, Matrix.one_mul, smul_mul_assoc]
        abel
    _ = (2 * s) • (W * J - W) := by
        nth_rewrite 1 [hJ]
        rw [smul_sub]
        module
    _ = (2 * s) • (W * (J - 1)) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = (2 * s) • (W * (s • (W * J))) := by
        congr 2
        nth_rewrite 1 [hJ]
        abel
    _ = (2 * s ^ 2) • (W * J * W) := by
        rw [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc W J W, ← hWJ,
          ← Matrix.mul_assoc]
        ring_nf

/-- `|(1 - s W)⁻¹| ≤ √n`, since `2 (1 - s W)⁻¹ = R + 1` with `R ∈ SO(n)`. -/
lemma mfrob_inv_one_sub_le (s : ℝ) : mfrob (1 - s • W)⁻¹ ≤ √n := by
  have hm := isUnit_det_one_sub_smul hW s
  have h2 : (2 : ℝ) • (1 - s • W)⁻¹ = cayley W s + 1 := by
    have : (1 - s • W) * (1 - s • W)⁻¹ = 1 := mul_nonsing_inv _ hm
    calc (2 : ℝ) • (1 - s • W)⁻¹ = ((1 + s • W) + (1 - s • W)) * (1 - s • W)⁻¹ := by
          rw [show (1 + s • W) + (1 - s • W) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) by
            module, smul_mul_assoc, Matrix.one_mul]
      _ = (1 + s • W) * (1 - s • W)⁻¹ + (1 - s • W) * (1 - s • W)⁻¹ := Matrix.add_mul _ _ _
      _ = cayley W s + 1 := by rw [this]; rfl
  have := mfrob_add_le (cayley W s) 1
  rw [← h2, mfrob_smul, mfrob_of_mem_SO (cayley_mem_SO hW s), mfrob_one] at this
  rw [abs_two] at this
  linarith

end Cayley

/-- The skew part `(A - Aᵀ)/2`. -/
def mskew (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A - A.transpose)

lemma mskew_transpose (A : Matrix (Fin n) (Fin n) ℝ) : (mskew A).transpose = -mskew A := by
  simp only [mskew, transpose_smul, transpose_sub, transpose_transpose]
  module

lemma msym_add_mskew (A : Matrix (Fin n) (Fin n) ℝ) : msym A + mskew A = A := by
  simp only [msym, mskew]
  module

lemma mfrob_mskew_le (A : Matrix (Fin n) (Fin n) ℝ) : mfrob (mskew A) ≤ mfrob A := by
  rw [mskew, mfrob_smul]
  have := mfrob_sub_le A A.transpose
  rw [mfrob_transpose] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

lemma toMat_one_add_smul (X : E n →L[ℝ] E n) (t : ℝ) : toMat (1 + t • X) = 1 + t • toMat X := by
  ext i j
  simp [Matrix.one_apply]

/-- **Linearization of the distance to `SO(n)`**: for `t ≥ 0`,
`dist(Id + t X, SO(n)) ≤ t |sym X| + (√n/2) t² |X|²`. -/
theorem distSO_one_add_smul_le (X : E n →L[ℝ] E n) {t : ℝ} (ht : 0 ≤ t) :
    distSO (1 + t • X) ≤ t * mfrob (msym (toMat X)) + √n / 2 * t ^ 2 * mfrob (toMat X) ^ 2 := by
  set M := toMat X
  set W := mskew M
  have hW : W.transpose = -W := mskew_transpose M
  set R := cayley W (t / 2)
  have hR : IsRotation (matL R) := (isRotation_matL_iff R).2 (cayley_mem_SO hW _)
  have h1 : toMat (1 + t • X) - R = t • msym M - (R - 1 - (2 * (t / 2)) • W) := by
    rw [toMat_one_add_smul]
    change 1 + t • M - R = _
    nth_rewrite 1 [← msym_add_mskew M]
    module
  calc distSO (1 + t • X) ≤ fnorm (1 + t • X - matL R) := distSO_le _ hR
    _ = mfrob (toMat (1 + t • X) - R) := by
        rw [mfrob_eq_fnorm, matL_sub, matL_toMat]
    _ ≤ mfrob (t • msym M) + mfrob (R - 1 - (2 * (t / 2)) • W) := by
        rw [h1]
        exact mfrob_sub_le _ _
    _ = t * mfrob (msym M) + mfrob ((2 * (t / 2) ^ 2) • (W * (1 - (t / 2) • W)⁻¹ * W)) := by
        rw [mfrob_smul, abs_of_nonneg ht, cayley_sub_one_sub hW]
    _ ≤ t * mfrob (msym M) + √n / 2 * t ^ 2 * mfrob M ^ 2 := by
        gcongr
        rw [mfrob_smul, abs_of_nonneg (by positivity)]
        have hJ := mfrob_inv_one_sub_le hW (t / 2)
        have hWM := mfrob_mskew_le M
        have hm1 := mfrob_mul_le (W * (1 - (t / 2) • W)⁻¹) W
        have hm2 := mfrob_mul_le W (1 - (t / 2) • W)⁻¹
        have h0 := mfrob_nonneg W
        have h0' := mfrob_nonneg (1 - (t / 2) • W)⁻¹
        calc 2 * (t / 2) ^ 2 * mfrob (W * (1 - (t / 2) • W)⁻¹ * W)
            ≤ 2 * (t / 2) ^ 2 * (mfrob W * √n * mfrob W) := by
              gcongr
              calc mfrob (W * (1 - (t / 2) • W)⁻¹ * W)
                  ≤ mfrob (W * (1 - (t / 2) • W)⁻¹) * mfrob W := hm1
                _ ≤ (mfrob W * mfrob (1 - (t / 2) • W)⁻¹) * mfrob W := by gcongr
                _ ≤ (mfrob W * √n) * mfrob W := by gcongr
          _ ≤ 2 * (t / 2) ^ 2 * (mfrob M * √n * mfrob M) := by
              gcongr
              exact mul_nonneg (mfrob_nonneg _) (Real.sqrt_nonneg _)
          _ = √n / 2 * t ^ 2 * mfrob M ^ 2 := by ring

end Rigidity.Laminate
