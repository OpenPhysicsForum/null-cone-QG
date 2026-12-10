/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.ProbabilisticTheory.State.Convex
public import Chandrasekaran2026.ForMathlib.VonNeumannAlgebra.Basic
public import Chandrasekaran2026.ForMathlib.CStarAlgebra.GNS.Basic

/-!
# Challenge: the type I algebra of arXiv:2611.34924v3, steps S3 and S4

The operator-algebraic chain of V. Chandrasekaran, *An algebraic quantization of gravity from the
null cone*, arXiv:2611.34924v3, Sections 4.5 and 5.1–5.3, as reviewed in
`docs/factor-algebras-review.tex` (steps S3 to S5, assumptions A5 to A8). Each statement is
proved in `Solution.lean` from the library; see `comparator.md`.

The physical inputs enter as hypotheses: purity of the state `ω` on the C⋆-algebra `A` (A5); a
nonzero closed subspace `K` of the GNS space, in the role of `P_D H_ω`, the range of the clock's
spectral projection (A6); and `FiniteDimensional ℂ K`, the conclusion of the sewing argument of
step S5 (A7, A8), which is not proved here.

The trusted base is Mathlib, Physlib, and the two definitions-only files imported above.
-/

@[expose] public section

open scoped ComplexOrder

namespace Challenge

open ProbabilisticTheory VonNeumannAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Step S3.3: the GNS representation of a pure state is irreducible, `π_ω(A)' = ℂ 1`. -/
theorem gnsCommutant_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure) :
    ∀ T ∈ ω.extend.gnsCommutant, ∃ c : ℂ, T = c • 1 := sorry

/-- Step S3.4, (4.28): for a pure state, `π_ω(A)'' = B(H_ω)`. -/
theorem gnsAlgebra_eq_top_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure) :
    ω.extend.gnsAlgebra = ⊤ := sorry

/-- Step S3.5: for a pure state, `π_ω(A)''` is a type I factor. -/
theorem gnsAlgebra_isTypeIFactor_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure) :
    IsTypeIFactor ω.extend.gnsAlgebra := sorry

/-- Step S4: the corner of `π_ω(A)''` by the projection onto `K` is all of `B(K)`. -/
theorem compress_surjective_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure)
    (K : Submodule ℂ ω.extend.GNS) [K.HasOrthogonalProjection] :
    ∀ y : K →L[ℂ] K, ∃ x ∈ ω.extend.gnsAlgebra, compress K x = y := sorry

/-- Steps S4 and S5: with `K` in the role of `H_D = P_D H_ω`, the algebra of the corner is all of
`B(K)`, a type I factor, and with the finiteness of S5 as a hypothesis it is the type I_n factor,
`n = dim K`. -/
theorem typeI_corner_of_isPure (ω : (ofCStarAlgebra A).State)
    (hω : ω.IsPure)                            -- A5
    (K : Submodule ℂ ω.extend.GNS) [CompleteSpace K] [Nontrivial K]   -- A6
    [FiniteDimensional ℂ K] :                  -- A7, A8 (step S5)
    (∀ y : K →L[ℂ] K, ∃ x ∈ ω.extend.gnsAlgebra, compress K x = y) ∧
      IsTypeIFactor (⊤ : VonNeumannAlgebra K) ∧
      IsSpatialTypeI (⊤ : VonNeumannAlgebra K) (Module.finrank ℂ K) := sorry

end Challenge
