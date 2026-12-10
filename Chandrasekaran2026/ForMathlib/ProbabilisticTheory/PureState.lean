/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.ProbabilisticTheory.State.Convex
public import Chandrasekaran2026.ForMathlib.CStarAlgebra.GNS.CyclicVector
public import Chandrasekaran2026.ForMathlib.VonNeumannAlgebra.Corner
public import Chandrasekaran2026.ForMathlib.VonNeumannAlgebra.Factor
public import Chandrasekaran2026.ForMathlib.VonNeumannAlgebra.Generate

/-!
# The GNS representation of a pure state

For a pure state `ω` on a unital C⋆-algebra `A`, the GNS representation is irreducible, so the
von Neumann algebra it generates is all of `B(H_ω)`, a type I factor, and its compression to any
closed subspace `K` is all of `B(K)`.

## Main statements

- `ProbabilisticTheory.State.IsPure.eq_smul_one_of_mem_gnsCommutant`: `π_ω(A)' = ℂ 1`.
- `ProbabilisticTheory.State.IsPure.gnsAlgebra_eq_top`: `π_ω(A)'' = B(H_ω)`.
- `ProbabilisticTheory.State.IsPure.gnsAlgebra_isTypeIFactor`: `π_ω(A)''` is a type I factor.
- `ProbabilisticTheory.State.IsPure.compress_gnsAlgebra_surjective`: every operator on a closed
  subspace `K` is the compression of an element of `π_ω(A)''`.
-/

@[expose] public section

open scoped ComplexOrder

namespace ProbabilisticTheory.State

open VonNeumannAlgebra

/- Declare a unital C⋆-algebra `A`. -/
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

instance (ω : (ofCStarAlgebra A).State) : Nontrivial ω.extend.GNS :=
  ω.extend.nontrivial_GNS (by simp)

/-- A positive functional dominated by a pure state is a multiple of it. -/
theorem IsPure.eq_smul_of_le {ω : (ofCStarAlgebra A).State} (hω : ω.IsPure) (φ : A →ₚ[ℂ] ℂ)
    (hφ : ∀ a : A, 0 ≤ a → φ a ≤ ω.extend a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ a, φ a = t * ω.extend a := sorry

/-- The GNS representation of a pure state is irreducible: `π_ω(A)' = ℂ 1`. -/
theorem IsPure.eq_smul_one_of_mem_gnsCommutant {ω : (ofCStarAlgebra A).State} (hω : ω.IsPure) :
    ∀ T ∈ ω.extend.gnsCommutant, ∃ c : ℂ, T = c • 1 := sorry

/-- For a pure state, `π_ω(A)'' = B(H_ω)`. -/
theorem IsPure.gnsAlgebra_eq_top {ω : (ofCStarAlgebra A).State} (hω : ω.IsPure) :
    ω.extend.gnsAlgebra = ⊤ :=
  generate_eq_top_of_centralizer _ hω.eq_smul_one_of_mem_gnsCommutant

/-- For a pure state, `π_ω(A)''` is a type I factor. -/
theorem IsPure.gnsAlgebra_isTypeIFactor {ω : (ofCStarAlgebra A).State} (hω : ω.IsPure) :
    IsTypeIFactor ω.extend.gnsAlgebra :=
  hω.gnsAlgebra_eq_top ▸ top_isTypeIFactor

/-- For a pure state, every operator on a closed subspace `K` is the compression of an element
of `π_ω(A)''`. -/
theorem IsPure.compress_gnsAlgebra_surjective {ω : (ofCStarAlgebra A).State} (hω : ω.IsPure)
    (K : Submodule ℂ ω.extend.GNS) [K.HasOrthogonalProjection] (y : K →L[ℂ] K) :
    ∃ x ∈ ω.extend.gnsAlgebra, compress K x = y := by
  obtain ⟨x, hx⟩ := compress_surjective K y
  exact ⟨x, hω.gnsAlgebra_eq_top ▸ mem_top x, hx⟩

end ProbabilisticTheory.State
