# Geometric rigidity and Korn's inequality in elasticity: Lean formalization

This repository contains a Lean 4 / Mathlib formalization of the main results of the lecture notes

> S. Conti, *Lecture notes on geometric rigidity and Korn's inequality in elasticity*, 2026,
> cvgmt preprint, <https://cvgmt.sns.it/paper/8306/>.

The notes refer to commit
[`c671836`](https://github.com/sergioconti/rigidity/tree/c67183651842cb267e2e4c786532ad6e18a03543)
of this repository.

Numbers of sections, theorems and lemmas refer to these notes.

## Main results

For `1 < p < ∞`, a connected `(L, R)`-Lipschitz set `Ω ⊂ ℝⁿ` (Definition A.1 of the notes) and
`u ∈ W^{1,p}(Ω; ℝⁿ)`, with constants `C = C(n, p, L, R)` (Theorem A.2):

* **Korn's inequality** (Theorem 2.1): there are a skew-symmetric matrix `A` and `b ∈ ℝⁿ` with
  `∫_Ω |Du - A|^p ≤ C ∫_Ω |Eu|^p` and `∫_Ω |u - (Ax + b)|^p ≤ C diam(Ω)^p ∫_Ω |Eu|^p`,
  `Eu = (Du + Duᵀ)/2`;
* **geometric rigidity** (Theorem 3.1, Friesecke–James–Müller): there are `Q ∈ SO(n)` and
  `b ∈ ℝⁿ` with `∫_Ω |Du - Q|^p ≤ C ∫_Ω dist^p(Du, SO(n))` and
  `∫_Ω |u - (Qx + b)|^p ≤ C diam(Ω)^p ∫_Ω dist^p(Du, SO(n))`;
* **Liouville's theorem** (Theorems 1.1 and 3.5): if `u` is locally Lipschitz in a connected open
  set and `Du ∈ SO(n)` almost everywhere, then `u` is affine;
* **both estimates fail for `p = 1` and for `p = ∞`** (Section 4), with smooth maps; for `p = 1`
  the counterexample is built from a laminate, as in the notes.

Tools proved on the way, of independent interest: the weighted Poincaré inequality on
`(L, R)`-Lipschitz sets with uniform constant (Theorem 2.9, `1 ≤ p < ∞`), the `L^p` boundedness
of the Helmholtz projection (Calderón–Zygmund, Theorem 2.6), Lipschitz truncation on `ℝⁿ` and on
cubes (Theorem 3.8, `1 ≤ p < ∞`), Whitney coverings, and further Sobolev-space results (see
[Structure](#structure)).

The formal proofs contain no `sorry` and use only the three standard axioms of Lean/Mathlib
(`propext`, `Classical.choice`, `Quot.sound`).

## How to check what is proved

Only the statements need to be read; the proofs are checked by Lean.

* [`Showcase/Statements.lean`](Showcase/Statements.lean) imports only Mathlib and states six key
  results in an elementary form, with short self-contained definitions: Korn's inequality and
  geometric rigidity for maps that are `C¹` in a connected bounded Lipschitz domain
  (`IsLipschitzDomain`: near each boundary point, `Ω` is the region below the graph of a Lipschitz
  function over a hyperplane; `C = C(n, p, Ω)`; Korn assumes `∫_Ω |Du|^p < ∞`), the weighted
  Poincaré inequality `∫_Ω |u - b|^p ≤ C ∫_Ω dist^p(x, ∂Ω) |Du|^p` (`1 ≤ p < ∞`, `u` `C¹` in
  `Ω`), the Calderón–Zygmund estimate `∫ |∂ᵢ∂ⱼφ|^p ≤ C ∫ |Δφ|^p` for `φ ∈ C^∞_c(ℝⁿ)`, and the
  failure of Korn's inequality and of geometric rigidity for `p = 1` (smooth maps on the unit
  cube, with explicit integrals `C ∫_Q |(Du + Duᵀ)/2| < ∫_Q |Du - A|`, resp.
  `C ∫_Q dist(Dv, SO(n)) < ∫_Q |Dv - A|`, for every matrix `A`).
  [`Showcase/Proofs.lean`](Showcase/Proofs.lean) derives them from the library and prints the
  axioms used.
* [`MainResults.lean`](MainResults.lean) states the main theorems in their strongest form (Korn,
  geometric rigidity, weighted Poincaré, Helmholtz projection, Lipschitz truncation, Liouville),
  with uniform constants on `(L, R)`-Lipschitz sets and `W^{1,p}` functions. The definitions they
  use (Lipschitz set, weak derivative, ...) are restated in the file and checked by `rfl` to
  coincide with those of the library. It also contains the counterexamples for `p = 1` and for
  `p = ∞` (smooth maps on the unit cube, with Mathlib's `L^p` norm `eLpNorm`, the essential
  supremum for `p = ∞`), stated with the elementary definitions of `Showcase/Statements.lean`.
* [`docs/formalization.pdf`](docs/formalization.pdf) (source
  [`docs/formalization.tex`](docs/formalization.tex)) lists, for every result of the notes, the
  corresponding Lean statement, and documents all deviations from the notes.

## What exactly is proved

| Lean | Lecture notes |
| --- | --- |
| `Rigidity.eventually_eq_affine_of_isRotation` (`Rigidity/Liouville.lean`) | Theorem 1.1 |
| `Rigidity.liouville2`, `Rigidity.liouville2_affine` (`Rigidity/Liouville2.lean`) | Theorem 3.5 (Liouville 2) |
| `Rigidity.BabyKorn.baby_korn` (`Rigidity/BabyKorn.lean`) | Lemma 2.4 |
| `Rigidity.KornProof.korn` (`Rigidity/Korn.lean`), `Rigidity.KornProof.korn_Lp` (`Rigidity/KornLp.lean`) | Theorem 2.1, `p = 2` and `1 < p < ∞` |
| `Rigidity.FJM.fjm` (`Rigidity/FJM.lean`), `Rigidity.FJMLp.fjm_Lp` (`Rigidity/FJMLp.lean`) | Theorem 3.1 with a general matrix (as in its proof), `p = 2` and `1 < p < ∞` |
| `Rigidity.FJMAffine.fjm_rotation_Lp`, `fjm_affine_Lp` (`Rigidity/FJMAffine.lean`); `Rigidity.KornProof.korn_affine_Lp` (`Rigidity/KornAffineLp.lean`) | Theorem 3.1 (with a rotation) and its affine form; Theorem 2.1 in affine form |
| `Sobolev.weighted_poincare`, `Sobolev.weighted_poincare_sobolev` (`Sobolev/WeightedPoincare*.lean`) | Theorem 2.9 |
| `Rigidity.CZ.helm_Lp`, `Rigidity.CZ.exists_czField` (`Rigidity/CZLp.lean`, `Rigidity/CZExtension.lean`) | Theorem 2.6 (as `L^p` bound for the Helmholtz projection) |
| `Rigidity.Truncation.lipschitz_truncation`, `lipschitz_truncation_vec` (`Rigidity/Truncation.lean`) | Theorem 3.8 (Lipschitz truncation), `1 ≤ p < ∞`, `Ω = ℝⁿ` or a cube |
| `Rigidity.Laminate.exists_lamination_step` (`Rigidity/LaminateStep.lean`) | Lemma 4.2, on boxes, normal `e_k` |
| `Rigidity.Laminate.exists_korn_L1_counterexample` (`Rigidity/LaminateKorn.lean`), `exists_smooth_korn_L1_counterexample` (`Rigidity/LaminateSmooth.lean`) | Theorem 4.3: Korn fails in `L¹`, Lipschitz and smooth `u`, `n ≥ 2` |
| `Rigidity.Laminate.exists_smooth_fjm_L1_counterexample` (`Rigidity/LaminateFJM.lean`) | Section 4: geometric rigidity fails in `L¹`, `n ≥ 2` |
| `Rigidity.Linfty.exists_smooth_korn_Linfty_counterexample`, `exists_smooth_fjm_Linfty_counterexample` (`Rigidity/LinftyCounterexample.lean`) | Lemmas 4.4 and 4.5: both estimates fail in `L^∞`, smooth maps |

Lipschitz sets are defined in `Sobolev/LipschitzSet.lean` (`Sobolev.IsLipschitzSet L R Ω`), weak
derivatives in the vendored library `Sobolev/DeGiorgi/` (`DeGiorgi.HasWeakPartialDeriv`).



## Relation to the lecture notes

* **Truncation.** The Lipschitz truncation theorem (Theorem 3.8) is formalized for `Ω = ℝⁿ` and
  for cubes, which is the case needed; balls are replaced by cubes in the maximal function.
* **Calderón–Zygmund.** For `p ≠ 2` the proofs use the `L^p` boundedness of the Helmholtz
  projection. The formalization proves it without singular integral kernels: `L²` theory, a
  Calderón–Zygmund decomposition of dyadic step functions, the weak-type `(1,1)` estimate,
  Marcinkiewicz interpolation and duality (`Rigidity/CZ*.lean`).
* **`p = ∞`.** The counterexamples of Lemmas 4.4 and 4.5 are formalized with smooth maps (the
  logarithmic profiles of the notes are regularized).
* **Laminates.** In Section 4 a laminate is formalized as a finite tree of rank-one splittings
  (`Rigidity.Laminate.Lam`), not as a measure. All splittings used have coordinate normals, so
  Lemma 4.2 is formalized on axis-parallel boxes, and the realization of a laminate by a
  Lipschitz map is obtained by iterating it on sub-boxes (`exists_realization`). The constants
  are cruder than in the notes. The construction is done directly in `ℝⁿ`, in the first two
  coordinates. The smooth counterexample is obtained by mollification. For the nonlinear
  estimate, `dist(Id + εF, SO(n)) ≤ ε |sym F| + (√n/2) ε² |F|²` is proved with the Cayley
  transform of the skew part of `F` (`Rigidity.Laminate.distSO_one_add_smul_le`).
* **Details.** All deviations from the notes are documented in
  [`docs/formalization.pdf`](docs/formalization.pdf).
* **Versions.** The proofs have been checked with Lean `v4.36.0` and Mathlib `v4.36.0`, as pinned
  in `lean-toolchain` and `lake-manifest.json`.

## Building and checking

### Requirements

* [elan](https://github.com/leanprover/elan) (the Lean version manager). The Lean version
  (`v4.36.0`) is pinned in `lean-toolchain` and is installed automatically.
* `git` and `curl`, and about 8 GB of free disk space for Mathlib.

### Build

```sh
git clone https://github.com/sergioconti/rigidity.git
cd rigidity
lake exe cache get     # download precompiled Mathlib (strongly recommended)
lake build             # the library (Rigidity, Sobolev) and MainResults
lake build Showcase MainResults   # print the axioms of the six showcase statements and of the main theorems
```

With the Mathlib cache, building the whole library from scratch takes about 4 minutes on a
machine with 36 cores (about 30 CPU minutes).

## Structure

| Directory | Content |
| --- | --- |
| `Rigidity/` | The results of the lecture notes: Liouville, Korn and FJM, harmonic functions (interior estimates, Weyl's lemma, the harmonic split), Whitney coverings, Lipschitz truncation, the Calderón–Zygmund estimate for the Helmholtz projection, laminates and the counterexamples for `p = 1` and `p = ∞` |
| `Sobolev/` | Sobolev-space tools: Lipschitz sets and their charts, partitions of unity, Meyers–Serrin, weighted Poincaré inequalities, affine changes of variables, Stampacchia's theorem for `p ≥ 1`; second weak derivatives (`W^{2,p}`, mollification, Leibniz rule) and averages over the thickness of a cylinder, which are not needed for the notes |
| `Sobolev/DeGiorgi/` | The Sobolev-space part of the Lean project DeGiorgi by S. Armstrong and J. Kempe (vendored, see below) |
| `Showcase/` | The main statements in plain Mathlib, and their derivation from the library |
| `MainResults.lean` | The main theorems in their strongest form, with the definitions they use |
| `docs/` | `formalization.tex` / `.pdf`: the formalized statements and the deviations from the notes |

## Sources

The main source of the formalization are the lecture notes cited above, whose sources are
discussed there. In addition, some parts of the formalization follow other texts by the author:

* the weighted Poincaré inequality on Lipschitz sets (`Sobolev/LipschitzSet.lean`,
  `Sobolev/Poincare1D.lean`, `Sobolev/WeightedPoincare*.lean`) follows Section 5 of
  S. Conti, B. Zwicknagl, *The tapering length of needles in martensite/martensite macrotwins*,
  Arch. Ration. Mech. Anal. **247** (2023), 63,
  [doi:10.1007/s00205-023-01882-9](https://doi.org/10.1007/s00205-023-01882-9);
* the proof of the Lipschitz truncation theorem (`Rigidity/Truncation*.lean`) follows the proof
  of Theorem 3.8 in the notes (from the author's unpublished lecture notes *Elasticity of thin
  sheets*, Universität Bonn, winter term 2024–25).

## Third-party code

The directory `Sobolev/DeGiorgi/` contains the Sobolev-space part of the Lean project
[DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) by Scott Armstrong and Julia Kempe
(arXiv:2604.05984), Copyright 2026 Scott Armstrong and Julia Kempe, licensed under the Apache
License 2.0, ported to Mathlib v4.36.0 and modified; see
[`Sobolev/DeGiorgi/NOTICE`](Sobolev/DeGiorgi/NOTICE), [`NOTICE`](NOTICE) and
[`PROVENANCE.md`](PROVENANCE.md). Code adapted from it is also contained in `Sobolev/Scaling.lean`,
`Sobolev/ZeroSetP.lean` and `Sobolev/SecondOrder.lean`, marked in their docstrings.

## Authorship and license

The Lean code in this repository, apart from the code derived from DeGiorgi, was written entirely
by the AI models Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), using Claude Code, under the
guidance of Sergio Conti, who specified the statements and the proof strategy and checked the
formal statements in `Showcase/Statements.lean` and `MainResults.lean`. The correctness of the proofs is checked by the
Lean kernel.

## Citation

If you use this code, please cite the lecture notes above:

```bibtex
@misc{Conti2026rigidity,
  author = {Conti, Sergio},
  title  = {Lecture notes on geometric rigidity and {K}orn's inequality in elasticity},
  year   = {2026},
  note   = {cvgmt preprint},
  url    = {https://cvgmt.sns.it/paper/8306/},
}
```

Metadata for citing the code itself are in [`CITATION.cff`](CITATION.cff).

Copyright (c) 2026 Sergio Conti.
The Lean code is released under the Apache License 2.0, see [`LICENSE`](LICENSE), and
[`NOTICE`](NOTICE) for the third-party code.
