/-!
# N81. Cutoff bounds for positive focusing

Fix a generator y and endpoint v in clock.tex, pp. 2–3. M13 supplies the
nonnegativity of the ordered quadratic form q on the form domain of Ξ.

For a given self-adjoint realization, spec is its spectrum, μ x f is the
integral of f against the vector spectral measure of x, and fc is the
real functional calculus. The localization law says that for λ in the
spectrum and b > λ one may select a nonzero vector supported in a bounded
spectral interval below b. This law does not require a point spectrum.

The proof derives the spectral lower bound from form positivity, then
checks the half exponential in the reader and the full exponential in
the note, including the norm squared of the half exponential.
-/

namespace NullCone.Focusing

open Std Lean.Grind

theorem positive_focusing {H : Type u} {R : Type v} [Field R]
    [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    [DecidableLE R]
    (cutoff : R) (hcut : 0 ≤ cutoff)
    (q : H → R) (dom : H → Prop) (hq : ∀ x, dom x → 0 ≤ q x)
    (norm : H → R) (pair : H → H → R) (spec : R → Prop)
    (hloc : ∀ s₀, spec s₀ → ∀ b, s₀ < b →
      ∃ x, dom x ∧ 0 < (norm x) ^ 2 ∧ q x ≤ b * (norm x) ^ 2)
    (μ : H → (R → R) → R) (measurableBounded : (R → R) → Prop)
    (hmass : ∀ c : R, measurableBounded (fun _ => c) ∧ ∀ x, μ x (fun _ => c) = c * (norm x) ^ 2)
    (hmono : ∀ f g, measurableBounded f → measurableBounded g →
      (∀ s, spec s → f s ≤ g s) → ∀ x, μ x f ≤ μ x g)
    (fc : (R → R) → H → H)
    (hfc : ∀ f, measurableBounded f → ∀ x, pair x (fc f x) = μ x f)
    (hsq : ∀ f, measurableBounded f → ∀ x, (norm (fc f x)) ^ 2 = μ x (fun s => f s * f s))
    (exp : R → R) (hexp : exp 0 = 1) (hadd : ∀ a b, exp (a + b) = exp a * exp b)
    (hinc : ∀ a b, a ≤ b → exp a ≤ exp b) :
    let cap := fun s => if s ≤ cutoff then s else cutoff
    let half := fun s => exp (cap s / 2)
    let full := fun s => exp (cap s)
    measurableBounded half → measurableBounded full →
    (∀ s, spec s → 0 ≤ s) ∧
    (∀ x, (norm x) ^ 2 ≤ pair x (fc half x) ∧
      pair x (fc half x) ≤ exp (cutoff / 2) * (norm x) ^ 2) ∧
    (∀ x, (norm x) ^ 2 ≤ pair x (fc full x) ∧
      pair x (fc full x) ≤ exp cutoff * (norm x) ^ 2) ∧
    (∀ x, (norm (fc half x)) ^ 2 = pair x (fc full x) ∧
      (norm x) ^ 2 ≤ (norm (fc half x)) ^ 2 ∧
      (norm (fc half x)) ^ 2 ≤ exp cutoff * (norm x) ^ 2) := by
  intro cap half full hhalf hfull
  have htwo : (0 : R) < 2 := by grind
  have hsum (s : R) : s / 2 + s / 2 = s := by
    have hinv := Field.mul_inv_cancel (Preorder.ne_of_gt htwo)
    rw [Field.div_eq_mul_inv]
    grind -linarith
  have hspec (s : R) (hs : spec s) : 0 ≤ s := by
    apply LinearOrder.le_of_not_lt
    intro hneg
    have hmid := hsum s
    have hlow : s < s / 2 := by grind
    have hhigh : s / 2 < 0 := by grind
    obtain ⟨x, hx, hpos, hbound⟩ := hloc s hs _ hlow
    exact not_le_of_gt (OrderedRing.mul_neg_of_neg_of_pos hhigh hpos)
      (le_trans (hq x hx) hbound)
  have hcap (s : R) (hs : spec s) : 0 ≤ cap s ∧ cap s ≤ cutoff := by
    have h := hspec s hs
    unfold cap
    split <;> grind
  have integrate (g : R → R) (hg : measurableBounded g) (b : R)
      (hb : ∀ s, spec s → 1 ≤ g s ∧ g s ≤ b) (x : H) :
      (norm x) ^ 2 ≤ pair x (fc g x) ∧ pair x (fc g x) ≤ b * (norm x) ^ 2 := by
    have hlo := hmono _ _ (hmass 1).1 hg (fun s hs => (hb s hs).1) x
    have hhi := hmono _ _ hg (hmass b).1 (fun s hs => (hb s hs).2) x
    rw [(hmass 1).2, Semiring.one_mul] at hlo
    rw [(hmass b).2] at hhi
    rw [hfc _ hg]
    exact ⟨hlo, hhi⟩
  have hfullBound := integrate full hfull (exp cutoff) fun s hs => by
    obtain ⟨h0, hR⟩ := hcap s hs
    exact ⟨hexp ▸ hinc _ _ h0, hinc _ _ hR⟩
  refine ⟨hspec, integrate half hhalf (exp (cutoff / 2)) ?_, hfullBound, ?_⟩
  · intro s hs
    obtain ⟨h0, hR⟩ := hcap s hs
    have hinv := Field.IsOrdered.inv_nonneg_iff.mpr (le_of_lt htwo)
    unfold half
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    exact ⟨hexp ▸ hinc _ _ (OrderedRing.mul_nonneg h0 hinv),
      hinc _ _ (OrderedRing.mul_le_mul_of_nonneg_right hR hinv)⟩
  · intro x
    have heq : (fun s => half s * half s) = full := by
      funext s
      unfold half full
      rw [← hadd, hsum]
    have hnorm : (norm (fc half x)) ^ 2 = pair x (fc full x) := by
      rw [hsq _ hhalf, heq, hfc _ hfull]
    exact ⟨hnorm, by rw [hnorm]; exact hfullBound x⟩

#print axioms positive_focusing

end NullCone.Focusing
