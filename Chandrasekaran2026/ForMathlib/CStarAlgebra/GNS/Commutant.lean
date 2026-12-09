/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Chandrasekaran2026.ForMathlib.CStarAlgebra.GNS.Basic

/-!
# Dominated functionals and the commutant of a GNS representation

## Main statements

- `PositiveLinearMap.exists_commutant_of_le`: a positive functional dominated by `f` is
  `a ↦ ⟪ξ, T π_f(a) ξ⟫` for some `0 ≤ T ≤ 1` in the commutant `π_f(A)'` (the Radon–Nikodym
  theorem for positive functionals).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PositiveLinearMap

/- Declare a unital C⋆-algebra `A`. -/
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive functional dominated by `f` is `a ↦ ⟪ξ, T π_f(a) ξ⟫` for some `0 ≤ T ≤ 1` in
the commutant `π_f(A)'`. -/
theorem exists_commutant_of_le (f φ : A →ₚ[ℂ] ℂ) (hφ : ∀ a : A, 0 ≤ a → φ a ≤ f a) :
    ∃ T ∈ f.gnsCommutant, 0 ≤ T ∧ T ≤ 1 ∧
      ∀ a, φ a = ⟪f.gnsCyclicVector, T (f.gnsStarAlgHom a f.gnsCyclicVector)⟫_ℂ := sorry

end PositiveLinearMap
