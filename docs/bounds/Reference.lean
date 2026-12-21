/-!
# C019. Change of reference action

v5, main.tex 1048–1083 and 4209–4245. Use the admissible *total actions* T
on the common reduced phase space as labels. The two references are
r false = I and r true = I+V. Thus S i t denotes S_{r i}(t − r i).
This single indexing is exactly the condition that F be admissible at I+V
iff V+F is admissible at I. No closure under arbitrary sums is required.

After identifying boundary frames, shift t u means u=tˢ for an interior
shift, phase c t u records the constant phase c of the action change,
and causal x n y z denotes (n+F, n, n+G, n+F+G) for F later than G.
All three relations refer to total actions, independently of the origin.
The last identity cancels the endpoint factors from the bra and ket.

The two algebras have C018's universal property. A solution of the source
relations in the target extends to a contractive unital *-homomorphism.
An endomorphism fixing the generators is the identity by density.
Neither a map between the two algebras nor its inverse is supplied.
K = ℂ and R = ℝ in the application. Take pos z to mean z is a nonnegative
real scalar. The pairing calculation itself holds for any ω. The pullback
evaluates b at ω(β b). The factors p, q are the initial and final phases,
with p' and q' their inverses.
-/
namespace NullCone.Reference

theorem reference_action
    {T : Type u} {A : Bool → Type v} {K : Type w} {R : Type t}
    [∀ i, Mul (A i)] [∀ i, OfNat (A i) 1] [∀ i, Add (A i)] [∀ i, SMul K (A i)]
    [LE R] [Zero K] [Add K] [Mul K] [OfNat K 1]
    (r : Bool → T) (S : (i : Bool) → T → A i)
    (star : {i : Bool} → A i → A i) (norm : {i : Bool} → A i → R)
    (shift : T → T → Prop) (phase : K → T → T → Prop)
    (causal : T → T → T → T → Prop)
    (assoc : ∀ {i} (a b c : A i), a * b * c = a * (b * c))
    (one_mul : ∀ {i} (a : A i), 1 * a = a)
    (mul_one : ∀ {i} (a : A i), a * 1 = a)
    (mul_scale : ∀ {i} (c : K) (a b : A i), a * (c • b) = c • (a * b))
    (rev : ∀ {i} (a b : A i), star (a * b) = star b * star a)
    (inv : ∀ {i} (a : A i), star (star a) = a)
    (trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z)
    (antisymm : ∀ {x y : R}, x ≤ y → y ≤ x → x = y)
    (assocK : ∀ x y z : K, x * y * z = x * (y * z))
    (one_mulK : ∀ x : K, 1 * x = x)
    (ω : A false → K) :
    let source := fun (i j : Bool) (s : T → A j) =>
      s (r i) = 1 ∧
      (∀ t, star (s t) * s t = 1) ∧ (∀ t, s t * star (s t) = 1) ∧
      (∀ t u, shift t u → s u = s t) ∧
      (∀ c t u, phase c t u → s u = c • s t) ∧
      (∀ x n y z, causal x n y z → s x * star (s n) * s y = s z)
    let hom := fun (i j : Bool) (f : A i → A j) =>
      f 1 = 1 ∧ (∀ a b, f (a * b) = f a * f b) ∧
      (∀ a, f (star a) = star (f a)) ∧ (∀ a b, f (a+b) = f a + f b) ∧
      (∀ (c : K) a, f (c • a) = c • f a) ∧ (∀ a, norm (f a) ≤ norm a)
    let state := fun (i : Bool) (η : A i → K) (pos : K → Prop) =>
      η 1 = 1 ∧ (∀ a b, η (a+b) = η a + η b) ∧
      (∀ (c : K) a, η (c • a) = c * η a) ∧ (∀ a, pos (η (star a * a)))
    (∀ i, source i i (S i)) →
    (∀ i j s, source i j s → ∃ f, hom i j f ∧ ∀ t, f (S i t) = s t) →
    (∀ i f, hom i i f → (∀ t, f (S i t) = S i t) → ∀ a, f a = a) →
    ∃ (β : A true → A false) (γ : A false → A true),
      hom true false β ∧ hom false true γ ∧
      (∀ t, β (S true t) = star (S false (r true)) * S false t) ∧
      (∀ t, γ (S false t) = star (S true (r false)) * S true t) ∧
      (∀ a, γ (β a) = a) ∧ (∀ b, β (γ b) = b) ∧
      (∀ a, norm (β a) = norm a) ∧
      (∀ pos, state false ω pos → state true (ω ∘ β) pos) ∧
      (∀ a b, (ω ∘ β) (star a * b) = ω (star (β a) * β b)) ∧
      (∀ a, (ω ∘ β) (star a * a) = 0 ↔ ω (star (β a) * β a) = 0) ∧
      (∀ p p' q q' bra U ket : K, p' * p = 1 → q' * q = 1 →
        (bra * q') * (q * U * p') * (p * ket) = bra * U * ket) := by
  intro source hom state given extend unique
  let rel := fun (i j : Bool) (t : T) => star (S j (r i)) * S j t
  have laws (i j : Bool) : source i j (rel i j) := by
    obtain ⟨_, left, right, dyn, phase_law, factor⟩ := given j
    refine ⟨left _, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      unfold rel
      rw [rev, inv, assoc, ← assoc (S j (r i)), right, one_mul, left]
    · intro t
      unfold rel
      rw [rev, inv, assoc, ← assoc (S j t), right, one_mul, left]
    · intro t u h
      unfold rel
      rw [dyn _ _ h]
    · intro c t u h
      unfold rel
      rw [phase_law _ _ _ h, mul_scale]
    · intro x n y z h
      unfold rel
      rw [rev, inv]
      simp only [assoc]
      rw [← assoc (S j (r i)), right, one_mul,
          ← assoc (S j x), factor x n y z h]
  have cancel (i j : Bool) (f : A i → A j) (g : A j → A i)
      (hf : hom i j f) (hg : hom j i g)
      (ef : ∀ t, f (S i t) = rel i j t)
      (eg : ∀ t, g (S j t) = rel j i t) : ∀ a, g (f a) = a := by
    obtain ⟨f1, fm, fs, fa, fc, fn⟩ := hf
    obtain ⟨g1, gm, gs, ga, gc, gn⟩ := hg
    apply unique i (fun a => g (f a))
    · exact ⟨(congrArg g f1).trans g1,
             fun a b => (congrArg g (fm a b)).trans (gm _ _),
             fun a => (congrArg g (fs a)).trans (gs _),
             fun a b => (congrArg g (fa a b)).trans (ga _ _),
             fun c a => (congrArg g (fc c a)).trans (gc _ _),
             fun a => trans (gn _) (fn a)⟩
    · intro t
      obtain ⟨normal, _, right, _⟩ := given i
      unfold rel at ef eg
      rw [ef, gm, gs, eg, eg, normal, mul_one, inv, ← assoc, right, one_mul]
  obtain ⟨β, hb, eb⟩ := extend true false _ (laws true false)
  obtain ⟨γ, hg, eg⟩ := extend false true _ (laws false true)
  have left := cancel _ _ β γ hb hg eb eg
  have right := cancel _ _ γ β hg hb eg eb
  have pair (a b : A true) : (ω ∘ β) (star a * b) = ω (star (β a) * β b) := by
    rw [Function.comp_apply, hb.2.1, hb.2.2.1]
  refine ⟨β, γ, hb, hg, eb, eg, left, right, ?_, ?_, pair, ?_, ?_⟩
  · intro a
    apply antisymm (hb.2.2.2.2.2 a)
    have h := hg.2.2.2.2.2 (β a)
    rwa [left] at h
  · intro pos hs
    obtain ⟨h1, add, scale, positive⟩ := hs
    obtain ⟨b1, _, _, ba, bc, _⟩ := hb
    exact ⟨(congrArg ω b1).trans h1,
           fun a b => (congrArg ω (ba a b)).trans (add _ _),
           fun c a => (congrArg ω (bc c a)).trans (scale _ _),
           fun a => (pair a a).symm ▸ positive (β a)⟩
  · intro a
    rw [pair]
  · intro p p' q q' bra U ket hp hq
    simp only [assocK]
    rw [← assocK p', hp, one_mulK, ← assocK q', hq, one_mulK]

#print axioms reference_action
end NullCone.Reference
