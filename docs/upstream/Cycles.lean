/- F50. Strong convergence along finite unions of cycles, with arbitrary index
types. The real pairing is the real part of the inner product. A neighbourhood
of x is specified by a positive tolerance on squared distance. -/
namespace NullCone.Cycles
open Std Lean.Grind

/-- Finite linear combinations of b are dense. Each P S is linear, idempotent,
has residual orthogonal to its range and fixes b i when cycle i belongs to S.
Lists represent finite families, ordered by membership inclusion. -/
theorem cycle_projections
    {H : Type u} {R : Type v} {K : Type w} {I : Type x} {C : Type y}
    [Zero H] [Add H] [Sub H] [SMul K H]
    [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (ip : H → H → R) (b : I → H) (cycle : I → C) (P : List C → H → H)
    (symm : ∀ x y, ip x y = ip y x)
    (sub : ∀ x y z, ip x (y-z) = ip x y - ip x z)
    (pos : ∀ x, 0 ≤ ip x x)
    (dense : ∀ x : H, ∀ t : R, 0 < t → ∃ l : List (I × K),
      let v := l.foldr (fun p y => p.2 • b p.1 + y) 0
      ip (x-v) (x-v) < t)
    (zero : ∀ S, P S 0 = 0)
    (add : ∀ S x y, P S (x + y) = P S x + P S y)
    (scale : ∀ S (a : K) x, P S (a • x) = a • P S x)
    (idem : ∀ S x, P S (P S x) = P S x)
    (orth : ∀ S x y, P S y = y → ip (x-P S x) y = 0)
    (cover : ∀ S i, cycle i ∈ S → P S (b i) = b i) :
    ∀ x : H, ∀ t : R, 0 < t → ∃ S₀ : List C, ∀ S : List C, S₀ ⊆ S →
      ip (x-P S x) (x-P S x) < t := by
  intro x t ht
  obtain ⟨l, close⟩ := dense x t ht
  refine ⟨l.map (fun a => cycle a.1), ?_⟩
  intro S large
  let span := fun t : List (I × K) => t.foldr (fun p y => p.2 • b p.1 + y) 0
  have fix : ∀ m : List (I × K), m.map (fun p => cycle p.1) ⊆ S → P S (span m) = span m := by
    intro m
    induction m with
    | nil => exact fun _ => zero S
    | cons a tail ih =>
      intro h
      have h₁ := cover S a.1 (h (List.mem_cons.mpr (Or.inl rfl)))
      have h₂ := ih (fun _ hz => h (List.mem_cons.mpr (Or.inr hz)))
      change P S (a.2 • b a.1 + span tail) = a.2 • b a.1 + span tail
      rw [add, scale, h₁, h₂]
  let v := span l
  let p := P S x
  have left (a b c : H) : ip (a-b) c = ip a c - ip b c := by
    rw [symm, sub, symm c a, symm c b]
  have ho : ip (x-p) (p-v) = 0 := by
    rw [sub, orth S x p (idem S x), orth S x v (fix l large)]
    exact AddCommGroup.sub_self _
  have pyth : ip (x-v) (x-v) - ip (x-p) (x-p) = ip (p-v) (p-v) := by
    have ho' := (symm (p-v) (x-p)).trans ho
    simp only [left, sub] at ho ho' ⊢
    grind only
  have h := OrderedAdd.sub_nonneg_iff.mp (pyth.symm ▸ pos (p-v) : 0 ≤ ip (x-v) (x-v) - ip (x-p) (x-p))
  exact lt_of_le_of_lt h close

#print axioms cycle_projections
end NullCone.Cycles
