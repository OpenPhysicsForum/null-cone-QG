/-!
M13. Ordered focusing in a quadratic form domain.
X is the common form domain. D₁ s x and weightedD₂ s x are representatives
of z₁′(s)x and exp(z₁(s)) z₂′(s)x, respectively, defined almost everywhere.
Use the real part of the pairing. In the second term exp(z₁) is the positive
square root of exp(2 z₁). No vector need be in the operator domain of
the full exponential. Neither derivative is extended to all of H.
-/
namespace NullCone.Shear
open Std Lean.Grind

theorem positive_ordered_shear
    {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {H : Type v} {X : Type w}
    (ip : H → H → R) (sq : ∀ x, 0 ≤ ip x x)
    (ε v : R) (hε : 0 ≤ ε)
    (D₁ weightedD₂ : R → X → H)
    (I : (R → R) → R) (Integrable : (R → R) → Prop)
    (zero : Integrable (fun _ => 0) ∧ I (fun _ => 0) = 0)
    (mono : ∀ f g, Integrable f → Integrable g →
      (∀ s, ε ≤ s → s ≤ v → f s ≤ g s) → I f ≤ I g) :
    let density := fun x s => s * (ip (D₁ s x) (D₁ s x) + ip (weightedD₂ s x) (weightedD₂ s x))
    let Q := fun x => (1/4 : R) * I (density x)
    ∀ x, Integrable (density x) → 0 ≤ Q x := by
  intro density Q x domain
  have positive_sum (s : R) (hs : ε ≤ s) (_ht : s ≤ v) : 0 ≤ density x s := by
    apply OrderedRing.mul_nonneg (le_trans hε hs)
    simpa only [AddCommMonoid.zero_add] using
      OrderedAdd.add_le_add (sq (D₁ s x)) (sq (weightedD₂ s x))
  have integral := mono _ _ zero.1 domain positive_sum
  rw [zero.2] at integral
  have factor : (0 : R) ≤ 1 / 4 := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    exact Field.IsOrdered.inv_nonneg_iff.mpr (OrderedRing.ofNat_nonneg 4)
  exact OrderedRing.mul_nonneg factor integral

#print axioms positive_ordered_shear
end NullCone.Shear
