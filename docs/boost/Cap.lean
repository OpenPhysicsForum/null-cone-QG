/-!
# The reflected cap, C031

For the gravitational application take W = exp(−s/2), P the clock projection
and F = sqrt(f_b(s)). The analytic continuation yielding W is an input.
We use only U†U = I, self-adjointness of W and P, and for the filtered
identity self-adjointness of F and its commutation with P and W.
No trace or normalizability of a closed preparation is assumed.
-/

namespace NullCone.Cap

variable {H : Type u} {K : Type v}

/-- Pairing convention linear in the second slot. -/
def Adjoint {H : Type u} {K : Type v} (ip : H → H → K) (A B : H → H) : Prop :=
  ∀ x y, ip (A x) y = ip x (B y)

def cap {H : Type u} (U W P : H → H) : H → H := U ∘ W ∘ P

def reflected {H : Type u} (D W P : H → H) : H → H := P ∘ W ∘ D

variable {ip : H → H → K} {U D W P F : H → H}

/-- Reflection reverses the order of the three maps. -/
theorem cap_adjoint (hU : Adjoint ip U D) (hW : Adjoint ip W W) (hP : Adjoint ip P P) :
    Adjoint ip (cap U W P) (reflected D W P) := by
  intro x y
  change ip (U (W (P x))) y = ip x (P (W (D y)))
  rw [hU, hW, hP]

/-- C†C = P W² P. The two occurrences of P need not be moved past W. -/
theorem reflected_product (W P : H → H) (hiso : ∀ x, D (U x) = x) :
    reflected D W P ∘ cap U W P = P ∘ W ∘ W ∘ P := by
  funext x
  change P (W (D (U (W (P x))))) = P (W (W (P x)))
  rw [hiso]

/-- The filtered reflected cap is the adjoint of C F. -/
theorem filtered_adjoint (hU : Adjoint ip U D) (hW : Adjoint ip W W)
    (hP : Adjoint ip P P) (hF : Adjoint ip F F) :
    Adjoint ip (cap U W P ∘ F) (F ∘ reflected D W P) := by
  intro x y
  change ip (cap U W P (F x)) y = ip x (F (reflected D W P y))
  rw [cap_adjoint hU hW hP, hF]

/-- (C F)† (C F) = F² P W² P for the commuting area filter. -/
theorem filtered_product (hiso : ∀ x, D (U x) = x)
    (hPF : ∀ x, P (F x) = F (P x)) (hWF : ∀ x, W (F x) = F (W x)) :
    (F ∘ reflected D W P) ∘ (cap U W P ∘ F) = F ∘ F ∘ P ∘ W ∘ W ∘ P := by
  funext x
  change F ((reflected D W P ∘ cap U W P) (F x)) = F (F (P (W (W (P x)))))
  rw [reflected_product W P hiso]
  simp only [Function.comp_apply, hPF, hWF]

open Lean.Grind
variable [Field K] [SMul K H]

/-- An eigenvector of a self-adjoint operator gives a scalar weight on
both sides of the pairing. This avoids assumptions about a trace. -/
theorem diagonal_weight (hU : Adjoint ip U D) (hW : Adjoint ip W W)
    (hP : Adjoint ip P P) (hiso : ∀ x, D (U x) = x)
    (hr : ∀ x y (a : K), ip x (a • y) = a * ip x y)
    {x : H} {w : K} (hx : P x = x) (hw : W x = w • x) :
    ip (cap U W P x) (cap U W P x) = w * w * ip x x := by
  rw [cap_adjoint hU hW hP]
  change ip x ((reflected D W P ∘ cap U W P) x) = _
  rw [reflected_product W P hiso]
  change ip x (P (W (W (P x)))) = _
  rw [← hP, hx, ← hW, hw, hr, ← hw, hW, hw, hr, Semiring.mul_assoc]

/-- On a normalized state of fixed area, w = exp(−s/2) gives weight exp(−s). -/
theorem fixed_area_weight (hU : Adjoint ip U D) (hW : Adjoint ip W W)
    (hP : Adjoint ip P P) (hiso : ∀ x, D (U x) = x)
    (hr : ∀ x y (a : K), ip x (a • y) = a * ip x y)
    {x : H} {w : K} (hx : P x = x) (hw : W x = w • x) (hn : ip x x = 1) :
    ip (cap U W P x) (cap U W P x) = w * w := by
  rw [diagonal_weight hU hW hP hiso hr hx hw, hn, Semiring.mul_one]

/-- A unit vector with half-boost eigenvalue w and filter eigenvalue r
has filtered weight r² w². The only scalar laws used are homogeneity
of the three factors and linearity in the second slot. -/
theorem filtered_weight (hU : Adjoint ip U D) (hW : Adjoint ip W W)
    (hP : Adjoint ip P P) (hF : Adjoint ip F F) (hiso : ∀ x, D (U x) = x)
    (hr : ∀ x y (a : K), ip x (a • y) = a * ip x y)
    (hPlin : ∀ (a : K) y, P (a • y) = a • P y)
    (hWlin : ∀ (a : K) y, W (a • y) = a • W y)
    (hFlin : ∀ (a : K) y, F (a • y) = a • F y)
    {x : H} {w r : K} (hx : P x = x) (hw : W x = w • x)
    (hf : F x = r • x) (hn : ip x x = 1) :
    ip ((cap U W P ∘ F) x) ((cap U W P ∘ F) x) = r * r * (w * w) := by
  rw [filtered_adjoint hU hW hP hF]
  change ip x (F ((reflected D W P ∘ cap U W P) (F x))) = _
  rw [reflected_product W P hiso]
  simp only [Function.comp_apply, hf, hx, hw, hPlin, hWlin, hFlin, hr, hn]
  grind

#print axioms cap_adjoint
#print axioms reflected_product
#print axioms filtered_adjoint
#print axioms filtered_product
#print axioms diagonal_weight
#print axioms fixed_area_weight
#print axioms filtered_weight

end NullCone.Cap
