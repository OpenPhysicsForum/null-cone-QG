/-
Copyright (c) 2026 Rodolfo R. Soldati. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodolfo R. Soldati
-/
module

public import Chandrasekaran2026.ForMathlib.VonNeumannAlgebra.Basic

/-!
# Corners of `B(H)`

## Main statements

- `VonNeumannAlgebra.compress_surjective`: the corner of `B(H)` by the orthogonal projection onto
  a closed subspace `K` is `B(K)`.
-/

@[expose] public section

namespace VonNeumannAlgebra

/- Declare a Hilbert space `H`. -/
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The corner of `B(H)` by `P` is `B(PH)`: every operator on `K` is the compression of an
operator on `H`. -/
theorem compress_surjective (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    Function.Surjective (compress K) := by
  intro y
  refine ⟨K.subtypeL ∘L y ∘L K.orthogonalProjectionOnto, ?_⟩
  ext v; simp [compress]

end VonNeumannAlgebra
