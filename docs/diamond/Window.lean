/-!
# A clock window commuting with a diffuse phase

Take H = L²(X, μ, V), U the multiplier by a phase z, and P a clock-window
projection. It suffices that z have null level sets. For X = ℝ and z(q) =
exp(iq), countability of each level set and nullity of singletons give this
hypothesis. For that application the realization of H, the description of
the phase fibers, and commutation of P with U are analytic inputs.

We prove the polynomial root bound, independence of every nonzero forward
orbit, and its persistence inside the range of any nonzero commuting P.
No analytic library or finite-dimensional spectral theorem is used.
-/

namespace NullCone.Window

open Lean.Grind

variable {C : Type u} [Field C]

/-- Coefficients in increasing degree, followed by the leading coefficient a.
For example, eval a [b, c] x = b + x (c + x a). -/
def eval (a : C) : List C → C → C
  | [], _ => a
  | b :: bs, x => b + x * eval a bs x

/-- Synthetic division by X − z. The leading coefficient stays a. -/
private def quotient (a z : C) : List C → List C
  | [] => []
  | b :: bs => eval a (b :: bs) z :: quotient a z bs

private theorem quotient_length (a z : C) (bs : List C) :
    (quotient a z bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [quotient, ih]

private theorem difference (a z x b : C) (bs : List C) :
    eval a (b :: bs) x - eval a (b :: bs) z =
      (x - z) * eval a (quotient a z bs) x := by
  induction bs generalizing b with
  | nil => simp only [eval, quotient]; grind
  | cons d ds ih =>
    have h := ih d
    simp only [eval, quotient] at h ⊢
    grind

/-- A degree-n polynomial with nonzero leading coefficient has its roots
covered by a list of at most n points. No algebraic closure is assumed. -/
theorem roots_bounded {a : C} (ha : a ≠ 0) (bs : List C) :
    ∃ roots : List C, roots.length ≤ bs.length ∧ ∀ x, eval a bs x = 0 → x ∈ roots := by
  suffices aux : ∀ (n : Nat) (cs : List C), cs.length = n →
      ∃ roots : List C, roots.length ≤ n ∧ ∀ x, eval a cs x = 0 → x ∈ roots from
    aux _ bs rfl
  intro n
  induction n with
  | zero =>
    intro cs hn
    have hnil : cs = [] := List.length_eq_zero_iff.mp hn
    subst cs
    exact ⟨[], Nat.le_refl _, fun _ hx => (ha hx).elim⟩
  | succ n ih =>
    intro cs hn
    cases cs with
    | nil => simp at hn
    | cons b cs =>
      by_cases hex : ∃ z, eval a (b :: cs) z = 0
      · obtain ⟨z, hz⟩ := hex
        have hlen : (quotient a z cs).length = n := by
          rw [quotient_length]
          exact Nat.succ.inj hn
        obtain ⟨roots, hcard, hroots⟩ := ih _ hlen
        refine ⟨z :: roots, Nat.succ_le_succ hcard, ?_⟩
        intro x hx
        apply List.mem_cons.mpr
        by_cases he : x = z
        · exact Or.inl he
        right
        apply hroots
        have h := difference a z x b cs
        rw [hx, hz, AddCommGroup.sub_self] at h
        have hne : x - z ≠ 0 := by grind
        have hinv := Field.inv_mul_cancel hne
        grind
      · exact ⟨[], Nat.zero_le _, fun x hx => (hex ⟨x, hx⟩).elim⟩

variable {X : Type v} {H : Type w} {V : Type t}

/-- The almost-everywhere laws used below. -/
structure AE (X : Type v) where
  holds : (X → Prop) → Prop
  all : ∀ {p}, (∀ x, p x) → holds p
  mono : ∀ {p q}, holds p → (∀ x, p x → q x) → holds q
  and : ∀ {p q}, holds p → holds q → holds (fun x => p x ∧ q x)
  countable : ∀ p : Nat → X → Prop, (∀ n, holds (p n)) → holds (fun x => ∀ n, p n x)

/-- Every individual phase value has zero measure. -/
def Diffuse (μ : AE X) (z : X → C) : Prop :=
  ∀ c, μ.holds (fun x => z x ≠ c)

omit [Field C] in
/-- For the coordinate phase exp(iq), a level set is covered by a translate
of 2πℤ, and the coordinate measure is absolutely continuous. -/
theorem diffuse_of_countable_fibers {μ : AE X} {z : X → C}
    (hsingle : ∀ y, μ.holds (fun x => x ≠ y))
    (hfiber : ∀ c, ∃ p : Nat → X, ∀ x, z x = c → ∃ n, x = p n) : Diffuse μ z := by
  intro c
  obtain ⟨p, hp⟩ := hfiber c
  have h := μ.countable (fun n x => x ≠ p n) (fun n => hsingle _)
  apply μ.mono h
  intro x hx he
  obtain ⟨n, hn⟩ := hp x he
  exact hx n hn

variable {μ : AE X} {z : X → C}

/-- A diffuse phase avoids the zeros of every nonzero polynomial almost everywhere. -/
theorem Diffuse.poly_ne_zero (hz : Diffuse μ z) {a : C} (ha : a ≠ 0) (bs : List C) :
    μ.holds (fun x => eval a bs (z x) ≠ 0) := by
  obtain ⟨roots, _, hroots⟩ := roots_bounded ha bs
  have avoid (L : List C) : μ.holds (fun x => z x ∉ L) := by
    induction L with
    | nil => exact μ.all (by simp)
    | cons b L ih =>
      exact μ.mono (μ.and (hz b) ih) fun x hx => fun hm =>
        (List.mem_cons.mp hm).elim hx.1 hx.2
  exact μ.mono (avoid roots) fun x hx he => hx (hroots (z x) he)

variable [Zero H] [Add H] [SMul C H] [Zero V] [Add V] [SMul C V]

/-- Representatives are only required to respect the operations almost
everywhere. The scalar-action laws on V are those of a vector space. -/
structure MultiplicationModel (μ : AE X) (z : X → C) (U : H → H)
    (V : Type t) [Zero V] [Add V] [SMul C V] where
  rep : H → X → V
  null_iff : ∀ f, f = 0 ↔ μ.holds (fun x => rep f x = 0)
  add : ∀ f g, μ.holds (fun x => rep (f + g) x = rep f x + rep g x)
  scale : ∀ (c : C) f, μ.holds (fun x => rep (c • f) x = c • rep f x)
  multiply : ∀ f, μ.holds (fun x => rep (U f) x = z x • rep f x)
  sum_scale : ∀ (a b : C) (v : V), (a + b) • v = a • v + b • v
  mul_scale : ∀ (a b : C) (v : V), (a * b) • v = a • b • v
  zero_scale : ∀ v : V, (0 : C) • v = 0
  one_scale : ∀ v : V, (1 : C) • v = v
  scale_zero : ∀ a : C, a • (0 : V) = 0

omit [Field C] in
/-- A finite linear combination of an ordered family. The leading term
uses coefficient a and index bs.length. -/
def combination (family : Nat → H) (a : C) (bs : List C) : H :=
  match bs with
  | [] => a • family 0
  | b :: tail => b • family 0 + combination (fun n => family (n + 1)) a tail

/-- The sequence f, Uf, U²f, … . -/
def orbit (U : H → H) (f : H) : Nat → H
  | 0 => f
  | n + 1 => orbit U (U f) n

variable {U : H → H} (M : MultiplicationModel μ z U V)

namespace MultiplicationModel

theorem rep_combination (a : C) (bs : List C) (f : H) :
    μ.holds (fun x => M.rep (combination (orbit U f) a bs) x =
      eval a bs (z x) • M.rep f x) := by
  induction bs generalizing f with
  | nil => exact M.scale a f
  | cons b bs ih =>
    have h := μ.and (M.add (b • f) (combination (orbit U (U f)) a bs))
      (μ.and (M.scale b f) (μ.and (ih (U f)) (M.multiply f)))
    apply μ.mono h
    intro x hx
    obtain ⟨hadd, hscale, htail, hphase⟩ := hx
    change M.rep (b • f + combination (orbit U (U f)) a bs) x =
      (b + z x * eval a bs (z x)) • M.rep f x
    rw [hadd, hscale, htail, hphase, M.sum_scale,
      CommSemiring.mul_comm (z x), M.mul_scale]

include M in
/-- If U acts by a diffuse phase, U has no eigenvector of any eigenvalue. -/
theorem no_eigenvector (hz : Diffuse μ z) {f : H} {c : C} (he : U f = c • f) :
    f = 0 := by
  apply (M.null_iff f).mpr
  apply μ.mono (μ.and (M.multiply f) (μ.and (M.scale c f) (hz c)))
  intro x hx
  obtain ⟨hU, hscale, hne⟩ := hx
  rw [he, hscale] at hU
  have hdiff : z x - c ≠ 0 := by grind
  have hneg : (z x - c) • M.rep f x = 0 := by
    rw [AddCommGroup.sub_eq_add_neg, M.sum_scale, ← hU, ← M.sum_scale,
      AddCommGroup.add_neg_cancel]
    exact M.zero_scale _
  calc
    _ = (1 : C) • M.rep f x := (M.one_scale _).symm
    _ = ((z x - c)⁻¹ * (z x - c)) • M.rep f x := by rw [Field.inv_mul_cancel hdiff]
    _ = _ := by rw [M.mul_scale, hneg, M.scale_zero]

include M in
/-- Every nontrivial finite linear combination of an orbit is nonzero.
The last nonzero coefficient is singled out, allowing arbitrary gaps. -/
theorem orbit_independent (hz : Diffuse μ z) {f : H} (hf : f ≠ 0)
    {a : C} (ha : a ≠ 0) (bs : List C) :
    combination (orbit U f) a bs ≠ 0 := by
  intro h
  have hzero := (M.null_iff _).mp h
  apply hf
  apply (M.null_iff f).mpr
  apply μ.mono (μ.and (hz.poly_ne_zero ha bs) (μ.and hzero (M.rep_combination a bs f)))
  intro x hx
  obtain ⟨hp, hzero', hval⟩ := hx
  rw [hval] at hzero'
  calc
    _ = (1 : C) • M.rep f x := (M.one_scale _).symm
    _ = ((eval a bs (z x))⁻¹ * eval a bs (z x)) • M.rep f x := by
      rw [Field.inv_mul_cancel hp]
    _ = _ := by rw [M.mul_scale, hzero', M.scale_zero]

end MultiplicationModel

/-- Range rank ≤ d via the dependence criterion. For every sequence in
the range, a relation among the first d+1 terms has a last nonzero
coefficient at some position ≤ d. -/
def RankAtMost (C : Type u) [Field C] {H : Type w} [Zero H] [Add H] [SMul C H]
    (P : H → H) (d : Nat) : Prop :=
  ∀ family : Nat → H, (∀ n, ∃ f, P f = family n) →
    ∃ (a : C) (bs : List C), a ≠ 0 ∧ bs.length ≤ d ∧ combination family a bs = 0

omit [Zero H] [Add H] in
/-- Commutation alone keeps each forward orbit of a range vector in the
range. The map P need not even be idempotent. -/
theorem orbit_in_range {P : H → H} (hcomm : ∀ f, P (U f) = U (P f))
    (f : H) (n : Nat) : P (orbit U f n) = orbit U (P f) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [orbit, ih, hcomm, orbit]

include M in
/-- A nonzero map commuting with a diffuse phase has infinite rank. -/
theorem infinite_window (hz : Diffuse μ z) {P : H → H}
    (hcomm : ∀ f, P (U f) = U (P f)) (hne : ∃ f, P f ≠ 0) :
    ∀ d : Nat, ¬ RankAtMost C P d := by
  obtain ⟨f, hf⟩ := hne
  intro d hd
  have hr (n : Nat) : ∃ g, P g = orbit U (P f) n :=
    ⟨orbit U f n, orbit_in_range hcomm f n⟩
  obtain ⟨a, bs, ha, _, hrel⟩ := hd (orbit U (P f)) hr
  exact M.orbit_independent hz hf ha bs hrel

#print axioms roots_bounded
#print axioms diffuse_of_countable_fibers
#print axioms MultiplicationModel.no_eigenvector
#print axioms MultiplicationModel.orbit_independent
#print axioms infinite_window

end NullCone.Window
