/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Chandrasekaran2026.ForMathlib.VonNeumannAlgebra.Basic

/-!
# `B(H)` is a type I factor

## Main statements

- `VonNeumannAlgebra.top_isFactor`: the center of `B(H)` is `ℂ 1`.
- `VonNeumannAlgebra.top_isTypeIFactor`: `B(H)` is a type I factor.
- `VonNeumannAlgebra.isSpatialTypeI_top`: on a space of finite dimension `n`, `B(H)` is the
  type I_n factor.
-/

@[expose] public section

namespace VonNeumannAlgebra

/- Declare a Hilbert space `H`. -/
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The center of `B(H)` is `ℂ 1`. -/
theorem top_isFactor : IsFactor (⊤ : VonNeumannAlgebra H) := sorry

/-- Every rank-one projection is minimal in `B(H)`, so `B(H)` is a type I factor. -/
theorem top_isTypeIFactor [Nontrivial H] : IsTypeIFactor (⊤ : VonNeumannAlgebra H) := sorry

theorem IsSpatialTypeI.isTypeIFactor {M : VonNeumannAlgebra H} {n : ℕ}
    (h : IsSpatialTypeI M n) (hn : n ≠ 0) : IsTypeIFactor M := sorry

/-- On a finite-dimensional space, `B(H)` is the type I_n factor with `n` the dimension. -/
theorem isSpatialTypeI_top [FiniteDimensional ℂ H] :
    IsSpatialTypeI (⊤ : VonNeumannAlgebra H) (Module.finrank ℂ H) :=
  ⟨rfl, inferInstance, rfl⟩

end VonNeumannAlgebra
