/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Chandrasekaran2026.ForMathlib.CStarAlgebra.GNS.Basic

/-!
# The cyclic vector of a GNS representation

For a positive linear functional `f` on a unital C⋆-algebra `A`, the class `ξ` of the unit in the
GNS space satisfies `π_f(a) ξ = [a]`, has dense orbit, and recovers `f` as `⟪ξ, π_f(a) ξ⟫ = f a`.

This addresses, in the unital case, the TODO of
[`Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/GelfandNaimarkSegal.lean#L30-L34),
which asks for a unit-norm cyclic vector `ζ` such that `a ↦ ⟪π(a) ζ, ζ⟫` is a state, in both the
unital and the non-unital case.

## Main statements

- `PositiveLinearMap.gnsStarAlgHom_cyclicVector`: `π_f(a) ξ = [a]`.
- `PositiveLinearMap.dense_range_gnsStarAlgHom_cyclicVector`: `ξ` is cyclic.
- `PositiveLinearMap.inner_gnsCyclicVector`: `⟪ξ, π_f(a) ξ⟫ = f a`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PositiveLinearMap

/- Declare a unital C⋆-algebra `A`. -/
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem gnsStarAlgHom_cyclicVector (f : A →ₚ[ℂ] ℂ) (a : A) :
    f.gnsStarAlgHom a f.gnsCyclicVector = ((f.toPreGNS a : f.PreGNS) : f.GNS) := sorry

theorem dense_range_gnsStarAlgHom_cyclicVector (f : A →ₚ[ℂ] ℂ) :
    Dense (Set.range fun a : A => f.gnsStarAlgHom a f.gnsCyclicVector) := sorry

theorem inner_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪f.gnsCyclicVector, f.gnsStarAlgHom a f.gnsCyclicVector⟫_ℂ = f a := sorry

theorem norm_sq_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) :
    ‖f.gnsCyclicVector‖ ^ 2 = (f 1).re := sorry

theorem nontrivial_GNS (f : A →ₚ[ℂ] ℂ) (h : f 1 ≠ 0) : Nontrivial f.GNS := sorry

end PositiveLinearMap
