/-!
# C027. One intermediate cut and fixed external vectors

The temporal cap terms cancel (C017). The resulting deformations add and
are time ordered. Use causal factorization at zero background (C018) and
the two cap unitaries (C025). The three analytic inputs below are exactly
the separate HilbertBasis lemmas in ForMathlib/HilbertBasis/Sums.lean,
specialized to a fixed Hilbert basis. The parameters let us check their
composition with the cap argument using only Init.

There is no function of the basis index in the external states and no
assumption about sewing a closed trace.
-/
namespace NullCone.Gluing

theorem one_cut
    {D : Type u} {Op : Type v} {H : Type w} {I : Type x} {K : Type y} {R : Type z}
    [Add D] [Mul Op] [Mul K] [Mul R] [LE R]
    (later : D → D → Prop) (S : D → Op) (unitary : Op → Prop)
    (act : Op → H → H) (ip : H → H → K) (basis : I → H)
    (norm : H → R) (abs : K → R)
    (HasSum : (I → K) → K → Prop) (Summable : (I → R) → Prop) (tsum : (I → R) → R)
    (causal : ∀ v₂ v₁, later v₂ v₁ → S (v₂ + v₁) = S v₂ * S v₁)
    (hasSum_inner_comp : ∀ (U₁ U₂ : Op) (φ ψ : H),
      HasSum (fun i => ip φ (act U₂ (basis i)) * ip (basis i) (act U₁ ψ))
        (ip φ (act (U₂ * U₁) ψ)))
    (summable_norm_inner_comp : ∀ (U₁ U₂ : Op) (φ ψ : H),
      Summable (fun i => abs (ip φ (act U₂ (basis i)) * ip (basis i) (act U₁ ψ))))
    (tsum_norm_inner_unitary_comp_le : ∀ {U₁ U₂ : Op}, unitary U₁ → unitary U₂ →
      ∀ φ ψ : H, tsum (fun i => abs (ip φ (act U₂ (basis i)) * ip (basis i) (act U₁ ψ)))
        ≤ norm φ * norm ψ)
    (v₁ v₂ glued : D) (match_caps : glued = v₂ + v₁) (order : later v₂ v₁)
    (h₁ : unitary (S v₁)) (h₂ : unitary (S v₂)) (φ ψ : H) :
    let a := fun i => ip φ (act (S v₂) (basis i)) * ip (basis i) (act (S v₁) ψ)
    S glued = S v₂ * S v₁ ∧
    HasSum a (ip φ (act (S glued) ψ)) ∧
    Summable (fun i => abs (a i)) ∧
    tsum (fun i => abs (a i)) ≤ norm φ * norm ψ := by
  have comp := (congrArg S match_caps).trans (causal v₂ v₁ order)
  refine ⟨comp, ?_, summable_norm_inner_comp _ _ φ ψ, tsum_norm_inner_unitary_comp_le h₁ h₂ φ ψ⟩
  rw [comp]
  exact hasSum_inner_comp _ _ φ ψ

#print axioms one_cut
end NullCone.Gluing
