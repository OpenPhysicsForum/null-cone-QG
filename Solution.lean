/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Physlib.ProbabilisticTheory.CStarAlgebra.State
public import Physlib.ProbabilisticTheory.State.Convex
public import Chandrasekaran2026.ForMathlib.ProbabilisticTheory.PureState

/-!
# Solution to `Challenge.lean`

The statements of `Challenge.lean`, verbatim, proved from the library. See `comparator.md`.
-/

@[expose] public section

open scoped ComplexOrder

namespace Challenge

open ProbabilisticTheory VonNeumannAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem gnsCommutant_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure) :
    ∀ T ∈ ω.extend.gnsCommutant, ∃ c : ℂ, T = c • 1 :=
  hω.eq_smul_one_of_mem_gnsCommutant

theorem gnsAlgebra_eq_top_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure) :
    ω.extend.gnsAlgebra = ⊤ :=
  hω.gnsAlgebra_eq_top

theorem gnsAlgebra_isTypeIFactor_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure) :
    IsTypeIFactor ω.extend.gnsAlgebra :=
  hω.gnsAlgebra_isTypeIFactor

theorem compress_surjective_of_isPure (ω : (ofCStarAlgebra A).State) (hω : ω.IsPure)
    (K : Submodule ℂ ω.extend.GNS) [K.HasOrthogonalProjection] :
    ∀ y : K →L[ℂ] K, ∃ x ∈ ω.extend.gnsAlgebra, compress K x = y :=
  hω.compress_gnsAlgebra_surjective K

theorem typeI_corner_of_isPure (ω : (ofCStarAlgebra A).State)
    (hω : ω.IsPure)
    (K : Submodule ℂ ω.extend.GNS) [CompleteSpace K] [Nontrivial K]
    [FiniteDimensional ℂ K] :
    (∀ y : K →L[ℂ] K, ∃ x ∈ ω.extend.gnsAlgebra, compress K x = y) ∧
      IsTypeIFactor (⊤ : VonNeumannAlgebra K) ∧
      IsSpatialTypeI (⊤ : VonNeumannAlgebra K) (Module.finrank ℂ K) :=
  ⟨hω.compress_gnsAlgebra_surjective K, top_isTypeIFactor, isSpatialTypeI_top⟩

end Challenge
