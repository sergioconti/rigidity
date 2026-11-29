/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.DeGiorgi.SobolevSpace
import Sobolev.DeGiorgi.SobolevPoincare
import Sobolev.DeGiorgi.PositivePart
import Sobolev.Scaling
import Sobolev.PoincareBox
import Sobolev.Poincare1D
import Sobolev.LipschitzSet
import Sobolev.ChartCoordinates
import Sobolev.WeightedPoincareBoundary
import Sobolev.WeightedPoincare
import Sobolev.WeightedPoincareSobolev
import Sobolev.WeightedPoincareVector
import Sobolev.PoincareBoxSobolev
import Sobolev.LipschitzWeak
import Sobolev.ZeroSetP
import Sobolev.SecondOrder
import Sobolev.ThicknessAverage
import Sobolev.GagliardoNirenberg

/-!
# Sobolev spaces: interface

Public interface to the Sobolev-space development, built on the vendored
`Sobolev/DeGiorgi` files (Apache 2.0, from the De Giorgi formalization).
Additional lemmas not in that library go here.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/
