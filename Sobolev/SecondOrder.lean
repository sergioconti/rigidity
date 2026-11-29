/-
Copyright (c) 2026 Sergio Conti, Scott Armstrong, Julia Kempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti, Scott Armstrong, Julia Kempe
-/
import Sobolev.DeGiorgi.SobolevSpace

/-!
# Second weak derivatives: `W^{2,p}` as iterated `W^{1,p}`

We define second weak derivatives by iterating the weak partial derivatives of the `DeGiorgi`
library: `HasWeakHessian G H u Ω` says that `G i = ∂ᵢ u` and `H i j = ∂ⱼ (G i) = ∂ⱼ ∂ᵢ u` weakly
on `Ω`. On top of this we define `MemW2p` and `MemW2pLoc` and prove

* classical `C²` functions have weak Hessian given by their classical second derivatives;
* the Leibniz rule to second order for the product with a smooth function;
* mollification on `ℝᵈ`: the convolution with a smooth compactly supported kernel commutes with
  first and second weak derivatives, and `ρₙ ⋆ u → u`, `∂ᵢ(ρₙ ⋆ u) → ∂ᵢu`,
  `∂ⱼ∂ᵢ(ρₙ ⋆ u) → ∂ⱼ∂ᵢu` in `L^p(ℝᵈ)`, `1 ≤ p < ∞`.

Symmetry of the weak Hessian is not needed and not proved.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.

Provenance: contains code adapted from the Lean project DeGiorgi by S. Armstrong and J. Kempe
(Apache License 2.0, see `Sobolev/DeGiorgi/NOTICE`), file
`DeGiorgi/SobolevSpace/Approximation.lean`: the proof of `pdC_convolution_left` follows a step of
the proof of `exists_smooth_compactSupport_W1p_approx_univ`, and the proofs of the mollification
limits (`MemW2p.tendsto_mollify`, `tendsto_eLpNorm_mollify_sub_restrict`,
`HasWeakHessian.tendsto_mollify_restrict`, `MemW2pLoc.tendsto_mollify_restrict`) follow the argument
of `tendsto_eLpNorm_normedConvolution_sub`. The other declarations are new.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convolution

namespace Sobolev

open DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Classical partial derivatives -/

/-- The classical partial derivative `∂ᵢ f(x) = Df(x) eᵢ`. -/
def pdC (i : Fin d) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

theorem pdC_def (i : Fin d) (f : E → ℝ) :
    pdC i f = fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem pdC_apply (i : Fin d) (f : E → ℝ) (x : E) :
    pdC i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Partial derivatives of a `Cᵐ` function are `Cⁿ` if `n + 1 ≤ m`. -/
theorem contDiff_pdC {m n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ m f) (hmn : n + 1 ≤ m)
    (i : Fin d) : ContDiff ℝ n (pdC i f) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

/-- Partial derivatives of a smooth function are smooth. -/
theorem contDiff_pdC_top {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (pdC i f) :=
  contDiff_pdC hf (by simp) i

theorem hasCompactSupport_pdC {f : E → ℝ} (hf : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (pdC i f) :=
  hf.fderiv_apply (𝕜 := ℝ) _

theorem tsupport_pdC_subset (i : Fin d) (f : E → ℝ) : tsupport (pdC i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

/-! ### Definitions -/

/-- `HasWeakHessian G H u Ω`: `G i` is the weak partial derivative `∂ᵢ u` on `Ω`, and `H i j` is
the weak partial derivative `∂ⱼ (G i)` on `Ω`, i.e. `H i j = ∂ⱼ ∂ᵢ u`. -/
def HasWeakHessian (G : Fin d → E → ℝ) (H : Fin d → Fin d → E → ℝ) (u : E → ℝ)
    (Ω : Set E) : Prop :=
  (∀ i, HasWeakPartialDeriv i (G i) u Ω) ∧ ∀ i j, HasWeakPartialDeriv j (H i j) (G i) Ω

/-- `u ∈ W^{2,p}(Ω)`: `u`, its weak gradient and its weak Hessian lie in `L^p(Ω)`. -/
def MemW2p (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) : Prop :=
  ∃ (G : Fin d → E → ℝ) (H : Fin d → Fin d → E → ℝ), HasWeakHessian G H u Ω ∧
    MemLp u p (volume.restrict Ω) ∧ (∀ i, MemLp (G i) p (volume.restrict Ω)) ∧
    ∀ i j, MemLp (H i j) p (volume.restrict Ω)

/-- `u ∈ W^{2,p}_loc(Ω)`: `u` has a weak Hessian on `Ω`, and `u`, its weak gradient and its weak
Hessian lie in `L^p(K)` for every compact `K ⊆ Ω`. -/
def MemW2pLoc (p : ℝ≥0∞) (u : E → ℝ) (Ω : Set E) : Prop :=
  ∃ (G : Fin d → E → ℝ) (H : Fin d → Fin d → E → ℝ), HasWeakHessian G H u Ω ∧
    ∀ K : Set E, IsCompact K → K ⊆ Ω →
      MemLp u p (volume.restrict K) ∧ (∀ i, MemLp (G i) p (volume.restrict K)) ∧
        ∀ i j, MemLp (H i j) p (volume.restrict K)

/-! ### Basic glue -/

theorem HasWeakHessian.restrict {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ} {u : E → ℝ}
    {Ω Ω' : Set E} (h : HasWeakHessian G H u Ω) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    HasWeakHessian G H u Ω' :=
  ⟨fun i => (h.1 i).restrict hΩ' hsub, fun i j => (h.2 i j).restrict hΩ' hsub⟩

/-- A `W^{2,p}` function is in `W^{1,p}`. -/
theorem MemW2p.memW1p {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E} (h : MemW2p p u Ω) :
    MemW1p p u Ω := by
  obtain ⟨G, H, hH, hu, hG, -⟩ := h
  exact ⟨hu, fun i => ⟨G i, hG i, hH.1 i⟩⟩

/-- The components of a weak gradient of a `W^{2,p}` function (with `L^p` Hessian) are in
`W^{1,p}`. -/
theorem HasWeakHessian.memW1p_grad {p : ℝ≥0∞} {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ}
    {u : E → ℝ} {Ω : Set E} (h : HasWeakHessian G H u Ω)
    (hG : ∀ i, MemLp (G i) p (volume.restrict Ω))
    (hH : ∀ i j, MemLp (H i j) p (volume.restrict Ω)) (i : Fin d) :
    MemW1p p (G i) Ω :=
  ⟨hG i, fun j => ⟨H i j, hH i j, h.2 i j⟩⟩

/-- `W^{2,p}(Ω) ⊆ W^{2,p}_loc(Ω)`. -/
theorem MemW2p.memW2pLoc {p : ℝ≥0∞} {u : E → ℝ} {Ω : Set E} (h : MemW2p p u Ω) :
    MemW2pLoc p u Ω := by
  obtain ⟨G, H, hH, hu, hG, hHp⟩ := h
  refine ⟨G, H, hH, fun K _ hK => ⟨?_, fun i => ?_, fun i j => ?_⟩⟩
  · exact hu.mono_measure (Measure.restrict_mono hK le_rfl)
  · exact (hG i).mono_measure (Measure.restrict_mono hK le_rfl)
  · exact (hHp i j).mono_measure (Measure.restrict_mono hK le_rfl)

/-- Restriction of `W^{2,p}` to a smaller open set. -/
theorem MemW2p.restrict {p : ℝ≥0∞} {u : E → ℝ} {Ω Ω' : Set E} (h : MemW2p p u Ω)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) : MemW2p p u Ω' := by
  obtain ⟨G, H, hH, hu, hG, hHp⟩ := h
  refine ⟨G, H, hH.restrict hΩ' hsub, ?_, fun i => ?_, fun i j => ?_⟩
  · exact hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  · exact (hG i).mono_measure (Measure.restrict_mono hsub le_rfl)
  · exact (hHp i j).mono_measure (Measure.restrict_mono hsub le_rfl)

/-- Restriction of `W^{2,p}_loc` to a smaller open set. -/
theorem MemW2pLoc.restrict {p : ℝ≥0∞} {u : E → ℝ} {Ω Ω' : Set E} (h : MemW2pLoc p u Ω)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) : MemW2pLoc p u Ω' := by
  obtain ⟨G, H, hH, hK⟩ := h
  exact ⟨G, H, hH.restrict hΩ' hsub, fun K hKc hKs => hK K hKc (hKs.trans hsub)⟩

/-- For `1 ≤ p`, a function in `L^p(K)` for every compact `K` is locally integrable. -/
theorem locallyIntegrable_of_forall_isCompact_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : ∀ K : Set E, IsCompact K → MemLp f p (volume.restrict K)) :
    LocallyIntegrable f volume := by
  refine locallyIntegrableOn_univ.1 ((locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).2 ?_)
  intro K _ hK
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf K hK).integrable hp

/-! ### (c) Classical `C²` functions -/

/-- A continuous function is in `L^p(K)` for every compact `K`. -/
theorem memLp_restrict_of_continuous {p : ℝ≥0∞} {f : E → ℝ} (hf : Continuous f) {K : Set E}
    (hK : IsCompact K) : MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall hC)

/-- The classical first and second partial derivatives of a `C²` function form a weak Hessian on
every open set. -/
theorem hasWeakHessian_of_contDiff {u : E → ℝ} (hu : ContDiff ℝ 2 u) {Ω : Set E}
    (hΩ : IsOpen Ω) :
    HasWeakHessian (fun i => pdC i u) (fun i j => pdC j (pdC i u)) u Ω := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  refine ⟨fun i => HasWeakPartialDeriv.of_contDiff hΩ h1, fun i j => ?_⟩
  have hi : ContDiff ℝ 1 (pdC i u) := contDiff_pdC (n := 1) hu (by norm_num) i
  exact HasWeakPartialDeriv.of_contDiff hΩ hi

/-- A `C²` function is in `W^{2,p}_loc(Ω)` for every open `Ω` and every `p`. -/
theorem memW2pLoc_of_contDiff {p : ℝ≥0∞} {u : E → ℝ} (hu : ContDiff ℝ 2 u) {Ω : Set E}
    (hΩ : IsOpen Ω) : MemW2pLoc p u Ω := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hi : ∀ i, ContDiff ℝ 1 (pdC i u) := fun i => contDiff_pdC (n := 1) hu (by norm_num) i
  refine ⟨_, _, hasWeakHessian_of_contDiff hu hΩ, fun K hK _ => ⟨?_, fun i => ?_, fun i j => ?_⟩⟩
  · exact memLp_restrict_of_continuous hu.continuous hK
  · exact memLp_restrict_of_continuous (hi i).continuous hK
  · exact memLp_restrict_of_continuous (contDiff_pdC (n := 0) (hi i) (by norm_num) j).continuous
      hK

/-- A compactly supported `C²` function is in `W^{2,p}(ℝᵈ)` for every `p`. -/
theorem memW2p_of_contDiff_hasCompactSupport {p : ℝ≥0∞} {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) : MemW2p p u Set.univ := by
  have hi : ∀ i, ContDiff ℝ 1 (pdC i u) := fun i => contDiff_pdC (n := 1) hu (by norm_num) i
  refine ⟨_, _, hasWeakHessian_of_contDiff hu isOpen_univ, ?_, fun i => ?_, fun i j => ?_⟩
  · exact (hu.continuous.memLp_of_hasCompactSupport huc).restrict _
  · exact ((hi i).continuous.memLp_of_hasCompactSupport (hasCompactSupport_pdC huc i)).restrict _
  · exact ((contDiff_pdC (n := 0) (hi i) (by norm_num) j).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_pdC (hasCompactSupport_pdC huc i) j)).restrict _

/-! ### (b) Leibniz rule to second order -/

/-- Sum rule for weak partial derivatives (with local integrability). -/
theorem hasWeakPartialDeriv_add {Ω : Set E} {i : Fin d} {f₁ f₂ g₁ g₂ : E → ℝ}
    (h₁ : HasWeakPartialDeriv i g₁ f₁ Ω) (h₂ : HasWeakPartialDeriv i g₂ f₂ Ω)
    (hf₁ : LocallyIntegrable f₁ (volume.restrict Ω))
    (hf₂ : LocallyIntegrable f₂ (volume.restrict Ω))
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hg₂ : LocallyIntegrable g₂ (volume.restrict Ω)) :
    HasWeakPartialDeriv i (fun x => g₁ x + g₂ x) (fun x => f₁ x + f₂ x) Ω := by
  intro φ hφ hφc hφΩ
  set e : E := EuclideanSpace.single i 1
  have hdφ_cont : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport fun x => fderiv ℝ φ x e := hφc.fderiv_apply (𝕜 := ℝ) e
  have i1 : Integrable (fun x => f₁ x * fderiv ℝ φ x e) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hf₁.integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
  have i2 : Integrable (fun x => f₂ x * fderiv ℝ φ x e) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hf₂.integrable_smul_right_of_hasCompactSupport hdφ_cont hdφ_supp
  have i3 : Integrable (fun x => g₁ x * φ x) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hg₁.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have i4 : Integrable (fun x => g₂ x * φ x) (volume.restrict Ω) := by
    simpa [smul_eq_mul] using hg₂.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have e1 := h₁ φ hφ hφc hφΩ
  have e2 := h₂ φ hφ hφc hφΩ
  simp_rw [add_mul]
  rw [integral_add i1 i2, integral_add i3 i4, e1, e2, neg_add]

/-- Product of a continuous function with a locally integrable function. -/
private theorem locInt_mul {Ω : Set E} {ψ f : E → ℝ} (hψ : Continuous ψ)
    (hf : LocallyIntegrable f (volume.restrict Ω)) :
    LocallyIntegrable (fun x => ψ x * f x) (volume.restrict Ω) :=
  hf.continuous_mul hψ

/-- Leibniz rule to second order: if `G, H` is a weak Hessian of `u` on the open set `Ω` (all
locally integrable) and `η` is smooth, then `η u` has weak gradient `η Gᵢ + ∂ᵢη u` and weak Hessian
`η Hᵢⱼ + ∂ⱼη Gᵢ + ∂ᵢη Gⱼ + ∂ⱼ∂ᵢη u`. -/
theorem HasWeakHessian.mul_smooth {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ}
    {u η : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (h : HasWeakHessian G H u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hu : LocallyIntegrable u (volume.restrict Ω))
    (hG : ∀ i, LocallyIntegrable (G i) (volume.restrict Ω))
    (hH : ∀ i j, LocallyIntegrable (H i j) (volume.restrict Ω)) :
    HasWeakHessian (fun i x => η x * G i x + pdC i η x * u x)
      (fun i j x => η x * H i j x + pdC j η x * G i x + (pdC i η x * G j x
        + pdC j (pdC i η) x * u x))
      (fun x => η x * u x) Ω := by
  have hηi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pdC i η) := fun i => contDiff_pdC_top hη i
  refine ⟨fun i => (h.1 i).mul_smooth hΩ hη hu (hG i), fun i j => ?_⟩
  have hA : HasWeakPartialDeriv j (fun x => η x * H i j x + pdC j η x * G i x)
      (fun x => η x * G i x) Ω := (h.2 i j).mul_smooth hΩ hη (hG i) (hH i j)
  have hB : HasWeakPartialDeriv j (fun x => pdC i η x * G j x + pdC j (pdC i η) x * u x)
      (fun x => pdC i η x * u x) Ω := (h.1 j).mul_smooth hΩ (hηi i) hu (hG j)
  have cη := hη.continuous
  have cηi : ∀ i, Continuous (pdC i η) := fun i => (hηi i).continuous
  refine hasWeakPartialDeriv_add hA hB (locInt_mul cη (hG i)) (locInt_mul (cηi i) hu) ?_ ?_
  · exact (locInt_mul cη (hH i j)).add (locInt_mul (cηi j) (hG i))
  · exact (locInt_mul (cηi i) (hG j)).add (locInt_mul (contDiff_pdC_top (hηi i) j).continuous hu)

/-- Product of a bounded continuous function with an `L^p` function. -/
private theorem memLp_mul_of_bdd {p : ℝ≥0∞} {μ : Measure E} {ψ f : E → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f p μ) : MemLp (fun x => ψ x * f x) p μ := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  refine hf.of_le_mul (c := C) (hψ.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- If `f ∈ L^p(supp ψ)` and `ψ` is continuous with compact support, then `ψ f ∈ L^p(ℝᵈ)`. -/
private theorem memLp_mul_of_loc {p : ℝ≥0∞} {ψ f : E → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hf : MemLp f p (volume.restrict (tsupport ψ))) :
    MemLp (fun x => ψ x * f x) p volume := by
  have h1 := memLp_mul_of_bdd hψ hψc hf
  have h2 : (tsupport ψ).indicator (fun x => ψ x * f x) = fun x => ψ x * f x :=
    Set.indicator_eq_self.2 ((Function.support_mul_subset_left _ _).trans (subset_tsupport ψ))
  rw [← h2]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport ψ).nullMeasurableSet).2 h1

/-- Leibniz rule in `W^{2,p}`: if `u ∈ W^{2,p}(Ω)`, `1 ≤ p`, and `η` is smooth with compact
support, then `η u ∈ W^{2,p}(Ω)`. -/
theorem MemW2p.mul_smooth {p : ℝ≥0∞} (hp : 1 ≤ p) {u η : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : MemW2p p u Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    MemW2p p (fun x => η x * u x) Ω := by
  obtain ⟨G, H, hH, hu, hG, hHp⟩ := h
  have hηi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pdC i η) := fun i => contDiff_pdC_top hη i
  have cη := hη.continuous
  have cηi : ∀ i, Continuous (pdC i η) := fun i => (hηi i).continuous
  have cηij : ∀ i j, Continuous (pdC j (pdC i η)) :=
    fun i j => (contDiff_pdC_top (hηi i) j).continuous
  have sηi : ∀ i, HasCompactSupport (pdC i η) := fun i => hasCompactSupport_pdC hηc i
  have sηij : ∀ i j, HasCompactSupport (pdC j (pdC i η)) :=
    fun i j => hasCompactSupport_pdC (sηi i) j
  refine ⟨_, _, hH.mul_smooth hΩ hη (hu.locallyIntegrable hp)
    (fun i => (hG i).locallyIntegrable hp) (fun i j => (hHp i j).locallyIntegrable hp),
    memLp_mul_of_bdd cη hηc hu, fun i => ?_, fun i j => ?_⟩
  · exact (memLp_mul_of_bdd cη hηc (hG i)).add (memLp_mul_of_bdd (cηi i) (sηi i) hu)
  · exact ((memLp_mul_of_bdd cη hηc (hHp i j)).add (memLp_mul_of_bdd (cηi j) (sηi j) (hG i))).add
      ((memLp_mul_of_bdd (cηi i) (sηi i) (hG j)).add (memLp_mul_of_bdd (cηij i j) (sηij i j) hu))

/-- Cutoff of a `W^{2,p}_loc(ℝᵈ)` function, with explicit witnesses: if `G, H` is a weak Hessian
of `u` on `ℝᵈ` with `u, G, H ∈ L^p_loc`, `1 ≤ p`, and `η` is smooth with compact support, then
`η u ∈ W^{2,p}(ℝᵈ)`, with the weak Hessian given by the Leibniz rule. -/
theorem HasWeakHessian.mul_smooth_compactSupport {p : ℝ≥0∞} (hp : 1 ≤ p)
    {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ} {u η : E → ℝ}
    (h : HasWeakHessian G H u Set.univ)
    (hloc : ∀ K : Set E, IsCompact K →
      MemLp u p (volume.restrict K) ∧ (∀ i, MemLp (G i) p (volume.restrict K)) ∧
        ∀ i j, MemLp (H i j) p (volume.restrict K))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    HasWeakHessian (fun i x => η x * G i x + pdC i η x * u x)
      (fun i j x => η x * H i j x + pdC j η x * G i x + (pdC i η x * G j x
        + pdC j (pdC i η) x * u x))
      (fun x => η x * u x) Set.univ ∧
    MemLp (fun x => η x * u x) p volume ∧
    (∀ i, MemLp (fun x => η x * G i x + pdC i η x * u x) p volume) ∧
    ∀ i j, MemLp (fun x => η x * H i j x + pdC j η x * G i x + (pdC i η x * G j x
        + pdC j (pdC i η) x * u x)) p volume := by
  have hηi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (pdC i η) := fun i => contDiff_pdC_top hη i
  have cη := hη.continuous
  have cηi : ∀ i, Continuous (pdC i η) := fun i => (hηi i).continuous
  have cηij : ∀ i j, Continuous (pdC j (pdC i η)) :=
    fun i j => (contDiff_pdC_top (hηi i) j).continuous
  have sηi : ∀ i, HasCompactSupport (pdC i η) := fun i => hasCompactSupport_pdC hηc i
  have sηij : ∀ i j, HasCompactSupport (pdC j (pdC i η)) :=
    fun i j => hasCompactSupport_pdC (sηi i) j
  have hu_li : LocallyIntegrable u volume :=
    locallyIntegrable_of_forall_isCompact_memLp hp fun K hK => (hloc K hK).1
  have hG_li : ∀ i, LocallyIntegrable (G i) volume := fun i =>
    locallyIntegrable_of_forall_isCompact_memLp hp fun K hK => (hloc K hK).2.1 i
  have hH_li : ∀ i j, LocallyIntegrable (H i j) volume := fun i j =>
    locallyIntegrable_of_forall_isCompact_memLp hp fun K hK => (hloc K hK).2.2 i j
  -- `L^p` of a product with a continuous compactly supported factor
  have m : ∀ {ψ f : E → ℝ}, Continuous ψ → HasCompactSupport ψ →
      (∀ K : Set E, IsCompact K → MemLp f p (volume.restrict K)) →
      MemLp (fun x => ψ x * f x) p volume :=
    fun hψ hψc hf => memLp_mul_of_loc hψ hψc (hf _ hψc)
  have mu : ∀ K : Set E, IsCompact K → MemLp u p (volume.restrict K) :=
    fun K hK => (hloc K hK).1
  have mG : ∀ i, ∀ K : Set E, IsCompact K → MemLp (G i) p (volume.restrict K) :=
    fun i K hK => (hloc K hK).2.1 i
  have mH : ∀ i j, ∀ K : Set E, IsCompact K → MemLp (H i j) p (volume.restrict K) :=
    fun i j K hK => (hloc K hK).2.2 i j
  refine ⟨h.mul_smooth isOpen_univ hη (by simpa using hu_li) (fun i => by simpa using hG_li i)
    (fun i j => by simpa using hH_li i j), m cη hηc mu, fun i => ?_, fun i j => ?_⟩
  · exact (m cη hηc (mG i)).add (m (cηi i) (sηi i) mu)
  · exact ((m cη hηc (mH i j)).add (m (cηi j) (sηi j) (mG i))).add
      ((m (cηi i) (sηi i) (mG j)).add (m (cηij i j) (sηij i j) mu))

/-- Cutoff of a `W^{2,p}_loc(ℝᵈ)` function: `η u ∈ W^{2,p}(ℝᵈ)` for `η` smooth with compact
support and `1 ≤ p`. -/
theorem MemW2pLoc.mul_smooth_compactSupport {p : ℝ≥0∞} (hp : 1 ≤ p) {u η : E → ℝ}
    (h : MemW2pLoc p u Set.univ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    MemW2p p (fun x => η x * u x) Set.univ := by
  obtain ⟨G, H, hH, hloc⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ :=
    hH.mul_smooth_compactSupport hp (fun K hK => hloc K hK (subset_univ K)) hη hηc
  exact ⟨_, _, h1, h2.restrict _, fun i => (h3 i).restrict _, fun i j => (h4 i j).restrict _⟩

/-! ### (a) Mollification on `ℝᵈ` -/

-- Adapted from DeGiorgi (Armstrong–Kempe, Apache-2.0), DeGiorgi/SobolevSpace/Approximation.lean,
-- a step in the proof of `exists_smooth_compactSupport_W1p_approx_univ`.
/-- The partial derivative of a convolution with a `C¹` compactly supported kernel falls on the
kernel. -/
theorem pdC_convolution_left {φ u : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hu : LocallyIntegrable u volume) (i : Fin d) (x : E) :
    pdC i (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (pdC i φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
  set ei : E := EuclideanSpace.single i 1
  let Dφ : E → E →L[ℝ] ℝ := fderiv ℝ φ
  have hfd := hφc.hasFDerivAt_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hφ hu x
  have hDφ_cont : Continuous Dφ := hφ.continuous_fderiv one_ne_zero
  have hDφ_compact : HasCompactSupport Dφ := hφc.fderiv (𝕜 := ℝ)
  have hfd' : pdC i (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      ((Dφ ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x)
        ei := by
    simpa [pdC, Dφ, ei] using congrArg (fun A : E →L[ℝ] ℝ => A ei) hfd.fderiv
  rw [hfd']
  calc
    ((Dφ ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ), volume] u) x) ei
        = ((u ⋆[ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip,
            volume] Dφ) x) ei := by
          simpa [ContinuousLinearMap.precompL, Dφ] using
            congrArg (fun F => F x ei)
              (MeasureTheory.convolution_flip
                (L := ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                (μ := volume) (f := u) (g := Dφ))
    _ = (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (fun y => Dφ y ei)) x :=
          MeasureTheory.convolution_precompR_apply (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) hu hDφ_compact hDφ_cont x ei
    _ = (((fun y => Dφ y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
          simpa [smul_eq_mul, mul_comm] using
            congrArg (fun F => F x)
              ((MeasureTheory.convolution_flip
                (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
                (μ := volume) (f := u) (g := fun y => Dφ y ei)).symm)

/-- Convolution with a smooth compactly supported kernel commutes with weak partial derivatives
on `ℝᵈ`: `∂ᵢ (φ ⋆ u) = φ ⋆ g` if `g = ∂ᵢ u` weakly on `ℝᵈ`. -/
theorem pdC_convolution_eq_of_hasWeakPartialDeriv {φ u g : E → ℝ} {i : Fin d}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u volume)
    (hw : HasWeakPartialDeriv i g u Set.univ) :
    pdC i (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  funext x
  rw [pdC_convolution_left (hφ.of_le (by simp)) hφc hu i x]
  exact convolution_fderiv_eq_convolution_weakPartial_univ hw hφ hφc x

/-- First derivatives of `φ ⋆ u` for a weak Hessian on `ℝᵈ`: `∂ᵢ (φ ⋆ u) = φ ⋆ Gᵢ`. -/
theorem HasWeakHessian.pdC_convolution {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ}
    {u φ : E → ℝ} (h : HasWeakHessian G H u Set.univ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u volume) (i : Fin d) :
    pdC i (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G i :=
  pdC_convolution_eq_of_hasWeakPartialDeriv hφ hφc hu (h.1 i)

/-- Second derivatives of `φ ⋆ u` for a weak Hessian on `ℝᵈ`: `∂ⱼ ∂ᵢ (φ ⋆ u) = φ ⋆ Hᵢⱼ`. -/
theorem HasWeakHessian.pdC_pdC_convolution {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ}
    {u φ : E → ℝ} (h : HasWeakHessian G H u Set.univ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hu : LocallyIntegrable u volume)
    {i : Fin d} (hG : LocallyIntegrable (G i) volume) (j : Fin d) :
    pdC j (pdC i (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) =
      φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H i j := by
  rw [h.pdC_convolution hφ hφc hu i]
  exact pdC_convolution_eq_of_hasWeakPartialDeriv hφ hφc hG (h.2 i j)

/-- Mollifications of a locally integrable function are smooth. -/
theorem contDiff_mollify {u : E → ℝ} (hu : LocallyIntegrable u volume) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) :=
  (shrinkingBump (d := d) n).hasCompactSupport_normed.contDiff_convolution_left _
    (shrinkingBump (d := d) n).contDiff_normed hu

/-- `ρₙ ⋆ u → u` in `L^p(ℝᵈ)`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollify_sub {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm (fun x =>
        ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
          - u x) (ENNReal.ofReal p) volume) atTop (𝓝 0) :=
  tendsto_eLpNorm_normedConvolution_sub hp hu

/-- `∂ᵢ (ρₙ ⋆ u) → ∂ᵢ u` in `L^p(ℝᵈ)`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_pdC_mollify_sub {p : ℝ} (hp : 1 ≤ p) {u g : E → ℝ} {i : Fin d}
    (hu : MemLp u (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume)
    (hw : HasWeakPartialDeriv i g u Set.univ) :
    Tendsto (fun n => eLpNorm (fun x =>
        pdC i ((shrinkingBump (d := d) n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - g x) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) :=
  tendsto_eLpNorm_fderiv_normedConvolution_sub hp hu hg hw

/-- `∂ⱼ ∂ᵢ (ρₙ ⋆ u) → Hᵢⱼ = ∂ⱼ ∂ᵢ u` in `L^p(ℝᵈ)`, `1 ≤ p < ∞`. -/
theorem HasWeakHessian.tendsto_eLpNorm_pdC_pdC_mollify_sub {p : ℝ} (hp : 1 ≤ p)
    {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ} {u : E → ℝ}
    (h : HasWeakHessian G H u Set.univ) (hu : MemLp u (ENNReal.ofReal p) volume) {i j : Fin d}
    (hG : MemLp (G i) (ENNReal.ofReal p) volume) (hH : MemLp (H i j) (ENNReal.ofReal p) volume) :
    Tendsto (fun n => eLpNorm (fun x =>
        pdC j (pdC i ((shrinkingBump (d := d) n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) x - H i j x) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  refine (tendsto_eLpNorm_fderiv_normedConvolution_sub hp hG hH (h.2 i j)).congr' ?_
  filter_upwards with n
  rw [h.pdC_convolution (shrinkingBump (d := d) n).contDiff_normed
    (shrinkingBump (d := d) n).hasCompactSupport_normed (hu.locallyIntegrable hp_enn) i]
  rfl

-- Proof follows `tendsto_eLpNorm_normedConvolution_sub` of DeGiorgi (Armstrong–Kempe, Apache-2.0),
-- DeGiorgi/SobolevSpace/Approximation.lean.
/-- Mollification of a `W^{2,p}(ℝᵈ)` function, `1 ≤ p < ∞`: there is a weak Hessian `G, H` such
that `ρₙ ⋆ u` is smooth and `ρₙ ⋆ u → u`, `∂ᵢ (ρₙ ⋆ u) → Gᵢ`, `∂ⱼ ∂ᵢ (ρₙ ⋆ u) → Hᵢⱼ` in
`L^p(ℝᵈ)`. -/
theorem MemW2p.tendsto_mollify {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (h : MemW2p (ENNReal.ofReal p) u Set.univ) :
    ∃ (G : Fin d → E → ℝ) (H : Fin d → Fin d → E → ℝ), HasWeakHessian G H u Set.univ ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) ((shrinkingBump (d := d) n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) ∧
      Tendsto (fun n => eLpNorm (fun x =>
          ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
            - u x) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n => eLpNorm (fun x =>
          pdC i ((shrinkingBump (d := d) n).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - G i x) (ENNReal.ofReal p) volume)
        atTop (𝓝 0)) ∧
      ∀ i j, Tendsto (fun n => eLpNorm (fun x =>
          pdC j (pdC i ((shrinkingBump (d := d) n).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) x - H i j x) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
  obtain ⟨G, H, hH, hu, hG, hHp⟩ := h
  rw [Measure.restrict_univ] at hu hG hHp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  exact ⟨G, H, hH, contDiff_mollify (hu.locallyIntegrable hp_enn),
    tendsto_eLpNorm_mollify_sub hp hu,
    fun i => tendsto_eLpNorm_pdC_mollify_sub hp hu (hG i) (hH.1 i),
    fun i j => hH.tendsto_eLpNorm_pdC_pdC_mollify_sub hp hu (hG i) (hHp i j)⟩

/-! ### Local convergence of mollifications -/

theorem shrinkingBump_rOut_le_one (n : ℕ) : (shrinkingBump (d := d) n).rOut ≤ 1 := by
  change ((n : ℝ) + 1)⁻¹ ≤ 1
  exact inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

/-- Locality of mollification: if `F = F'` on `B(0, R + 1)`, then `ρₙ ⋆ F = ρₙ ⋆ F'` on
`B̄(0, R)`. -/
theorem mollify_congr_ball {F F' : E → ℝ} {R : ℝ}
    (heq : ∀ y ∈ Metric.ball (0 : E) (R + 1), F y = F' y) (n : ℕ) {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) R) :
    ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x =
      ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F') x := by
  rw [convolution_def, convolution_def]
  congr 1
  funext t
  by_cases ht : t ∈ Function.support ((shrinkingBump (d := d) n).normed volume)
  · rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at ht
    rw [mem_closedBall_zero_iff] at hx
    have hr := shrinkingBump_rOut_le_one (d := d) n
    have hxt : x - t ∈ Metric.ball (0 : E) (R + 1) := by
      rw [mem_ball_zero_iff]
      calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le _ _
        _ < R + 1 := by linarith
    rw [heq _ hxt]
  · rw [Function.notMem_support] at ht
    simp [ht]

-- Proof follows `tendsto_eLpNorm_normedConvolution_sub` of DeGiorgi (Armstrong–Kempe, Apache-2.0),
-- DeGiorgi/SobolevSpace/Approximation.lean.
/-- `ρₙ ⋆ F → F` in `L^p(K)` for every compact `K`, if `F ∈ L^p_loc(ℝᵈ)`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollify_sub_restrict {p : ℝ} (hp : 1 ≤ p) {F : E → ℝ}
    (hF : ∀ K : Set E, IsCompact K → MemLp F (ENNReal.ofReal p) (volume.restrict K))
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun n => eLpNorm (fun x =>
        ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x
          - F x) (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨R, hR0, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  let η : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hη1 : ∀ y ∈ Metric.ball (0 : E) (R + 1), F y = η y * F y := fun y hy => by
    rw [η.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hF' : MemLp (fun y => η y * F y) (ENNReal.ofReal p) volume :=
    memLp_mul_of_loc η.continuous η.hasCompactSupport (hF _ η.hasCompactSupport)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_mollify_sub hp hF') (fun n => zero_le) (fun n => ?_)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  have hxb := hKR hx
  have hxb' : x ∈ Metric.ball (0 : E) (R + 1) := by
    rw [mem_closedBall_zero_iff] at hxb
    rw [mem_ball_zero_iff]
    linarith
  simp only
  rw [mollify_congr_ball hη1 n hxb, ← hη1 x hxb']

-- Proof follows `tendsto_eLpNorm_normedConvolution_sub` of DeGiorgi (Armstrong–Kempe, Apache-2.0),
-- DeGiorgi/SobolevSpace/Approximation.lean.
/-- Local convergence of mollifications for `W^{2,p}_loc(ℝᵈ)`, `1 ≤ p < ∞`: on every compact
`K`, `ρₙ ⋆ u → u`, `∂ᵢ (ρₙ ⋆ u) → Gᵢ`, `∂ⱼ ∂ᵢ (ρₙ ⋆ u) → Hᵢⱼ` in `L^p(K)`. -/
theorem HasWeakHessian.tendsto_mollify_restrict {p : ℝ} (hp : 1 ≤ p)
    {G : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ} {u : E → ℝ}
    (h : HasWeakHessian G H u Set.univ)
    (hloc : ∀ K : Set E, IsCompact K →
      MemLp u (ENNReal.ofReal p) (volume.restrict K) ∧
        (∀ i, MemLp (G i) (ENNReal.ofReal p) (volume.restrict K)) ∧
        ∀ i j, MemLp (H i j) (ENNReal.ofReal p) (volume.restrict K))
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun n => eLpNorm (fun x =>
        ((shrinkingBump (d := d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
          - u x) (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun n => eLpNorm (fun x =>
        pdC i ((shrinkingBump (d := d) n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - G i x)
          (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun x =>
        pdC j (pdC i ((shrinkingBump (d := d) n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) x - H i j x)
          (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hu_li : LocallyIntegrable u volume :=
    locallyIntegrable_of_forall_isCompact_memLp hp_enn fun K hK => (hloc K hK).1
  have hG_li : ∀ i, LocallyIntegrable (G i) volume := fun i =>
    locallyIntegrable_of_forall_isCompact_memLp hp_enn fun K hK => (hloc K hK).2.1 i
  refine ⟨tendsto_eLpNorm_mollify_sub_restrict hp (fun K hK => (hloc K hK).1) hK,
    fun i => ?_, fun i j => ?_⟩
  · refine (tendsto_eLpNorm_mollify_sub_restrict hp (fun K hK => (hloc K hK).2.1 i) hK).congr'
      (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [h.pdC_convolution (shrinkingBump (d := d) n).contDiff_normed
      (shrinkingBump (d := d) n).hasCompactSupport_normed hu_li i]
  · refine (tendsto_eLpNorm_mollify_sub_restrict hp (fun K hK => (hloc K hK).2.2 i j) hK).congr'
      (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [h.pdC_pdC_convolution (shrinkingBump (d := d) n).contDiff_normed
      (shrinkingBump (d := d) n).hasCompactSupport_normed hu_li (hG_li i) j]

-- Proof follows `tendsto_eLpNorm_normedConvolution_sub` of DeGiorgi (Armstrong–Kempe, Apache-2.0),
-- DeGiorgi/SobolevSpace/Approximation.lean.
/-- Local convergence of mollifications for `u ∈ W^{2,p}_loc(ℝᵈ)`, `1 ≤ p < ∞`. -/
theorem MemW2pLoc.tendsto_mollify_restrict {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (h : MemW2pLoc (ENNReal.ofReal p) u Set.univ) :
    ∃ (G : Fin d → E → ℝ) (H : Fin d → Fin d → E → ℝ), HasWeakHessian G H u Set.univ ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) ((shrinkingBump (d := d) n).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) ∧
      ∀ K : Set E, IsCompact K →
        Tendsto (fun n => eLpNorm (fun x =>
            ((shrinkingBump (d := d) n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - u x)
            (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0) ∧
        (∀ i, Tendsto (fun n => eLpNorm (fun x =>
            pdC i ((shrinkingBump (d := d) n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x - G i x)
            (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0)) ∧
        ∀ i j, Tendsto (fun n => eLpNorm (fun x =>
            pdC j (pdC i ((shrinkingBump (d := d) n).normed volume
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) x - H i j x)
            (ENNReal.ofReal p) (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨G, H, hH, hloc⟩ := h
  have hloc' := fun K hK => hloc K hK (subset_univ K)
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_le_ofReal hp : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  exact ⟨G, H, hH, contDiff_mollify
    (locallyIntegrable_of_forall_isCompact_memLp hp_enn fun K hK => (hloc' K hK).1),
    fun K hK => hH.tendsto_mollify_restrict hp hloc' hK⟩

end Sobolev
