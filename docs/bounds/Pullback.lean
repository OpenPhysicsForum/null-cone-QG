/-!
# C049. The second variation at a fixed reference event

V. Chandrasekaran, v5, main.tex 779–783, 939–944 and 3372–3379.

T, V and U are smooth families of spacetime tensors, spacetime vector
fields and reference tensors, respectively. For the field-dependent local
map X, pull is X* and χ i is (δᵢX) ∘ X⁻¹. D and DV differentiate the
spacetime fields at fixed spacetime point. Dref holds the reference
point fixed. Thus varying χ includes varying the inverse of X.

The hypotheses are the first variation of a moving pullback, additivity
and the product rule for the bilinear operation (v,T) ↦ ℒᵥ T.
We retain the order δⱼδᵢ. The formula therefore also applies to the
commuting variations of v5 without interchanging Lie derivatives.
-/

namespace NullCone.Pullback

theorem second_variation
    {I : Type u} {T : Type v} {V : Type w} {U : Type x} [Add T]
    (pull : T → U) (χ : I → V) (lie : V → T → T)
    (D : I → T → T) (DV : I → V → V) (Dref : I → U → U)
    (assoc : ∀ a b c : T, a + b + c = a + (b + c))
    (comm : ∀ a b : T, a + b = b + a)
    (first : ∀ i t, Dref i (pull t) = pull (D i t + lie (χ i) t))
    (d_add : ∀ i a b, D i (a + b) = D i a + D i b)
    (lie_add : ∀ v a b, lie v (a + b) = lie v a + lie v b)
    (d_lie : ∀ i v t, D i (lie v t) = lie v (D i t) + lie (DV i v) t)
    (i j : I) (g : T) :
    Dref j (Dref i (pull g)) =
      pull (D j (D i g) + lie (χ j) (D i g) + lie (χ i) (D j g) +
            lie (DV j (χ i)) g + lie (χ j) (lie (χ i) g)) := by
  rw [first i, first j, d_add, d_lie, lie_add]
  have swap (a b c : T) : a + (b + c) = b + (a + c) := by
    rw [← assoc, comm a b, assoc]
  simp only [assoc]
  rw [swap (lie (DV j (χ i)) g) (lie (χ j) (D i g)),
      swap (lie (χ i) (D j g)) (lie (χ j) (D i g))]

#print axioms second_variation
end NullCone.Pullback
