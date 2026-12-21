/-!
# C025. A source unitary acts unitarily between caps

v5, main.tex 1570–1575 and 1583–1590. We work in the completed GNS
representation. Write [b] = π(b)ξ. The admissibility of the real Hamiltonian
deformation and the resulting unitary source U in the algebra are inputs.
No purity, trace, or finite-dimensionality hypothesis is used.

In the Hilbert-space application K = ℂ, R = ℝ, and radius z = √(Re z).
The pairing is linear in its second variable. Only the displayed laws are
needed. The distance formula for [b] states exactly how approximations from
the dense GNS orbit pass to the extension.
-/

namespace NullCone.GNS

theorem cap_evolution {A : Type u} {H : Type v} {K : Type w} {R : Type t}
    [Mul A] [OfNat A 1] [Zero K] [Add K] [Mul K] [Sub K]
    [Zero H] [Add H] [Sub H] [SMul K H]
    (star : A → A) (ω : A → K) (π : A → H → H) (ξ : H)
    (ip : H → H → K) (norm : H → R) (radius : K → R)
    (hstate : ∀ b, ip ξ (π b ξ) = ω b)
    (hunit : ∀ x, π 1 x = x)
    (hmul : ∀ a b x, π (a * b) x = π a (π b x))
    (hadj : ∀ a x y, ip (π a x) y = ip x (π (star a) y))
    (hnull : ∀ x, ip x x = 0 ↔ x = 0)
    (hsep : ∀ x y, (∀ z, ip z x = ip z y) → x = y)
    (hlin : ∀ z (c : K) x y, ip z (c • x + y) = c * ip z x + ip z y)
    (hsub : ∀ z x y, ip z (x - y) = ip z x - ip z y)
    (hnorm : ∀ x, norm x = radius (ip x x))
    (U : A) (hleft : star U * U = 1) (hright : U * star U = 1) :
    (∀ b c, ω (star (U * b) * (U * c)) = ω (star b * c)) ∧
    (∀ b, ω (star (U * b) * (U * b)) = 0 ↔ ω (star b * b) = 0) ∧
    (∀ b, π (U * b) ξ = 0 ↔ π b ξ = 0) ∧
    (∀ b c, π (U * b) ξ = π (U * c) ξ ↔ π b ξ = π c ξ) ∧
    (∀ b, π U (π b ξ) = π (U * b) ξ) ∧
    (∀ b, π (star U) (π b ξ) = π (star U * b) ξ) ∧
    (∀ (c : K) x y, π U (c • x + y) = c • π U x + π U y) ∧
    (∀ x y, ip (π U x) (π U y) = ip x y) ∧
    (∀ x, norm (π U x) = norm x) ∧
    (∀ x y, norm (π U x - π U y) = norm (x - y)) ∧
    (∀ x b, norm (π U x - π (U * b) ξ) = norm (x - π b ξ)) ∧
    (∀ x, π (star U) (π U x) = x) ∧ (∀ x, π U (π (star U) x) = x) := by
  have left (x : H) : π (star U) (π U x) = x := by
    rw [← hmul, hleft, hunit]
  have right (x : H) : π U (π (star U) x) = x := by
    rw [← hmul, hright, hunit]
  have pair (x y : H) : ip (π U x) (π U y) = ip x y := by
    rw [hadj, left]
  have gns (b c : A) : ip (π b ξ) (π c ξ) = ω (star b * c) := by
    rw [hadj, ← hmul, hstate]
  have preserve (b c : A) : ω (star (U * b) * (U * c)) = ω (star b * c) := by
    rw [← gns, ← gns, hmul U b, hmul U c, pair]
  have isometry (x : H) : norm (π U x) = norm x := by
    rw [hnorm, pair, ← hnorm]
  have move (z x : H) : ip z (π U x) = ip (π (star U) z) x :=
    (congrArg (fun w => ip w (π U x)) (right z).symm).trans (pair _ _)
  have linear (c : K) (x y : H) : π U (c • x + y) = c • π U x + π U y := by
    apply hsep
    intro z
    rw [move, hlin, hlin, move, move]
  have dist (x y : H) : norm (π U x - π U y) = norm (x - y) := by
    have hdiff : π U (x - y) = π U x - π U y := by
      apply hsep
      intro z
      rw [move, hsub, hsub, move, move]
    rw [← hdiff, isometry]
  refine ⟨preserve, ?_, ?_, ?_, fun b => (hmul U b ξ).symm,
    fun b => (hmul (star U) b ξ).symm, linear, pair, isometry, dist, ?_, left, right⟩
  · intro b
    rw [preserve]
  · intro b
    rw [← hnull, ← hnull, gns, gns, preserve]
  · intro b c
    rw [hmul U b, hmul U c]
    constructor
    · intro h
      have h' := congrArg (π (star U)) h
      rwa [left, left] at h'
    · exact congrArg (π U)
  · intro x b
    rw [hmul U b, dist]

#print axioms cap_evolution

end NullCone.GNS
