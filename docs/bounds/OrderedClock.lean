/-!
N83. Uniform bounds and closedness for the ordered clock.

Use the real part of the inner product. Write m = sqrt(4πA) and
c = sqrt(A/(4π)), so c*m = A. The radial square root T satisfies
T (B x) = x for x in the domain of B = a^(-1/2). The N82 bound on a
is given here in quadratic form notation. No factor is commuted.

Y is the integration space for the pair (y,v), with v in [ε,1].
The field identities can be taken on a common full-measure set.
N81 gives the two squared norm estimates for the cutoff half-exponential E.
The limiting domain consists of those vectors of Dom B on which all
cutoff energies have a common upper bound. On this domain Qlim is their
least upper bound. Outside their domains the values of forms are unused.

Closedness uses ambient Hilbert convergence and the Cauchy criterion
for the squared form seminorm. Only completeness of the graph of B
is an input. Density of the limiting domain is not needed.
-/
namespace NullCone.OrderedClock
open Std Lean.Grind

theorem uniform_lower_bound
    {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {H : Type v} [AddCommGroup H] {Y : Type w}
    (ip : H → H → R)
    (nonneg : ∀ z, 0 ≤ ip z z)
    (symm : ∀ x y, ip x y = ip y x)
    (sub : ∀ x y z, ip x (y-z) = ip x y - ip x z)
    (A c m ε : R) (hA : 0 < A) (hc : 0 ≤ c) (scale : c * m = A) (cap : ε < 1)
    (a T B : H → H) (domain : H → Prop)
    (domSub : ∀ x y, domain x → domain y → domain (x-y))
    (radius : ∀ z, ip z (a z) ≤ m * ip z z)
    (root : ∀ z, ip (T z) (T z) = ip z (a z))
    (inverse : ∀ x, domain x → T (B x) = x)
    (ρ : Y → H → H) (E : R → Y → H → H)
    (exp : R → R) (expPos : ∀ r, 0 < exp r)
    (focus : ∀ r, 0 ≤ r → ∀ y z, ip z z ≤ ip (E r y z) (E r y z) ∧
      ip (E r y z) (E r y z) ≤ exp r * ip z z)
    (linear : ∀ r, 0 ≤ r → ∀ x z, domain x → domain z → ∀ y,
      E r y (ρ y (B (x-z))) = E r y (ρ y (B x)) - E r y (ρ y (B z)))
    (integrable : (Y → R) → Prop) (integral : (Y → R) → R)
    (mono : ∀ f g, integrable f → integrable g → (∀ y, f y ≤ g y) → integral f ≤ integral g)
    (scaling : ∀ b f, integrable f → integrable (fun y => b * f y) ∧
      integral (fun y => b * f y) = b * integral f)
    (add : ∀ f g, integrable f → integrable g → integrable (fun y => f y + g y) ∧
      integral (fun y => f y + g y) = integral f + integral g)
    (norm : ∀ z, integrable (fun y => ip (ρ y z) (ρ y z)) ∧
      integral (fun y => ip (ρ y z) (ρ y z)) = (1-ε) * A * ip z z)
    (Q : R → H → R) (Qlim : H → R) (finite : H → Prop)
    (ordered : ∀ r, 0 ≤ r → ∀ x, domain x →
      let f := fun y => E r y (ρ y (B x))
      integrable (fun y => ip (f y) (f y)) ∧
      Q r x = integral (fun y => ip (f y) (f y)))
    (support : ∀ x, finite x → domain x)
    (bounded : ∀ x, domain x → ∀ b, (∀ r, 0 ≤ r → Q r x ≤ b) → finite x)
    (supremum : ∀ x, finite x → ∀ r, 0 ≤ r → Q r x ≤ Qlim x)
    (least : ∀ x, finite x → ∀ b, (∀ r, 0 ≤ r → Q r x ≤ b) → Qlim x ≤ b) :
    let tendZero := fun (q : H → R) (u : Nat → H) (x : H) =>
      ∀ δ : R, 0 < δ → ∃ N : Nat, ∀ n : Nat, N ≤ n → q (x - u n) ≤ δ
    let cauchy := fun (q : H → R) (u : Nat → H) =>
      ∀ δ : R, 0 < δ → ∃ N : Nat, ∀ i j : Nat, N ≤ i → N ≤ j → q (u i - u j) ≤ δ
    let closed := fun (D : H → Prop) (q : H → R) =>
      ∀ (u : Nat → H) (x : H), (∀ n, D (u n)) → tendZero (fun z => ip z z) u x →
        cauchy q u → D x ∧ tendZero q u x
    closed domain (fun z => ip (B z) (B z)) →
    (∀ r, 0 ≤ r → ∀ x, domain x → (1-ε) * c * ip x x ≤ Q r x) ∧
    (∀ x, finite x → (1-ε) * c * ip x x ≤ Qlim x) ∧
    (∀ r, 0 ≤ r → ∀ x, domain x →
      (1-ε) * A * ip (B x) (B x) ≤ Q r x ∧
      Q r x ≤ exp r * ((1-ε) * A * ip (B x) (B x))) ∧
    (∀ r, 0 ≤ r → closed domain (Q r)) ∧ closed finite Qlim := by
  intro tendZero cauchy closed graph
  have diffShift (x n j : H) : (x-j)-(n-j) = x-n := by
    rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.sub_eq_add_neg n j,
      AddCommGroup.neg_add, AddCommGroup.neg_neg, AddCommMonoid.add_comm (-n) j,
      ← AddCommMonoid.add_assoc, AddCommGroup.sub_add_cancel, ← AddCommGroup.sub_eq_add_neg]
  have recover (x n : H) : n - (n - n - (x - n)) = x := by
    rw [AddCommGroup.sub_self, AddCommGroup.sub_eq_add_neg (0 : H), AddCommMonoid.zero_add,
      AddCommGroup.sub_eq_add_neg n, AddCommGroup.neg_neg, AddCommMonoid.add_comm,
      AddCommGroup.sub_add_cancel]
  have kpos := OrderedRing.mul_pos (OrderedAdd.sub_pos_iff.mpr cap) hA
  have comparison (r : R) (hr : 0 ≤ r) (x : H) (hx : domain x) :
      (1-ε)*A * ip (B x) (B x) ≤ Q r x ∧
      Q r x ≤ exp r * ((1-ε)*A * ip (B x) (B x)) := by
    have hn := norm (B x)
    have ho := ordered r hr x hx
    have he := scaling (exp r) _ hn.1
    rw [← hn.2, ho.2, ← he.2]
    exact ⟨mono _ _ hn.1 ho.1 (fun y => (focus r hr y _).1),
      mono _ _ ho.1 he.1 (fun y => (focus r hr y _).2)⟩
  have lower (r : R) (hr : 0 ≤ r) (x : H) (hx : domain x) :
      (1-ε) * c * ip x x ≤ Q r x := by
    have h : ip x x ≤ m * ip (B x) (B x) := by
      have t := radius (B x)
      rwa [← root, inverse x hx] at t
    have hp := OrderedRing.mul_nonneg (le_of_lt (OrderedAdd.sub_pos_iff.mpr cap)) hc
    calc
      _ ≤ (1-ε)*c * (m * ip (B x) (B x)) := OrderedRing.mul_le_mul_of_nonneg_left h hp
      _ = (1-ε)*A * ip (B x) (B x) := by rw [← scale]; grind (ematch := 0) only
      _ ≤ Q r x := (comparison r hr x hx).1
  have left (x y z : H) : ip (x-y) z = ip x z - ip y z := by
    rw [symm, sub, symm z x, symm z y]
  have diff (x z : H) : ip (x-z) (x-z) ≤ 2 * ip x x + 2 * ip z z := by
    have h := nonneg (x - (z - z - z))
    simp only [left, sub] at h ⊢
    grind (ematch := 0) only
  have triangle (r : R) (hr : 0 ≤ r) (x z : H) (hx : domain x) (hz : domain z) :
      Q r (x-z) ≤ 2 * Q r x + 2 * Q r z := by
    have ho := ordered r hr (x-z) (domSub x z hx hz)
    have h₁ := ordered r hr x hx
    have h₂ := ordered r hr z hz
    have h₃ := scaling 2 _ h₁.1
    have h₄ := scaling 2 _ h₂.1
    have h₅ := add _ _ h₃.1 h₄.1
    rw [ho.2, h₁.2, h₂.2, ← h₃.2, ← h₄.2, ← h₅.2]
    apply mono _ _ ho.1 h₅.1
    intro y
    simp only [linear r hr x z hx hz]
    exact diff _ _
  have two : (0 : R) ≤ 2 := OrderedRing.ofNat_nonneg 2
  have double {a b c d : R} (h : a ≤ b) (k : c ≤ d) :
      2 * a + 2 * c ≤ 2 * b + 2 * d :=
    OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left h two)
      (OrderedRing.mul_le_mul_of_nonneg_left k two)
  have finiteSub (x z : H) (hx : finite x) (hz : finite z) : finite (x-z) := by
    apply bounded _ (domSub x z (support x hx) (support z hz)) (2 * Qlim x + 2 * Qlim z)
    intro r hr
    exact le_trans (triangle r hr x z (support x hx) (support z hz))
      (double (supremum x hx r hr) (supremum z hz r hr))
  have cutoffClosed (r : R) (hr : 0 ≤ r) : closed domain (Q r) := by
    intro u x hu hux hq
    have hb : cauchy (fun z => ip (B z) (B z)) u := by
      intro δ hδ
      obtain ⟨N, hN⟩ := hq _ (OrderedRing.mul_pos kpos hδ)
      refine ⟨N, ?_⟩
      intro i j hi hj
      exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left kpos).mp
        (le_trans (comparison r hr _ (domSub _ _ (hu i) (hu j))).1 (hN i j hi hj))
    obtain ⟨hx, hbx⟩ := graph u x hu hux hb
    refine ⟨hx, ?_⟩
    intro δ hδ
    let k := exp r * ((1-ε)*A)
    have hk : 0 < k := OrderedRing.mul_pos (expPos r) kpos
    obtain ⟨N, hN⟩ := hbx _ (OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hk) hδ)
    refine ⟨N, ?_⟩
    intro n hn
    calc
      _ ≤ exp r * ((1-ε)*A * ip (B (x-u n)) (B (x-u n))) :=
        (comparison r hr _ (domSub _ _ hx (hu n))).2
      _ = k * ip (B (x-u n)) (B (x-u n)) := (Semiring.mul_assoc _ _ _).symm
      _ ≤ k * (k⁻¹ * δ) := OrderedRing.mul_le_mul_of_nonneg_left (hN n hn) (le_of_lt hk)
      _ = δ := by rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt hk),
        Semiring.one_mul]
  have hzero : (0 : R) ≤ 0 := le_refl _
  refine ⟨lower, fun x hx => le_trans (lower 0 hzero x (support x hx))
    (supremum x hx 0 hzero), comparison, cutoffClosed, ?_⟩
  intro u x hu hux hq
  have huD (n) := support _ (hu n)
  have each (r : R) (hr : 0 ≤ r) : domain x ∧ tendZero (Q r) u x := by
    apply cutoffClosed r hr u x huD hux
    intro δ hδ
    obtain ⟨N, hN⟩ := hq δ hδ
    exact ⟨N, fun i j hi hj => le_trans (supremum _ (finiteSub _ _ (hu i) (hu j)) r hr)
      (hN i j hi hj)⟩
  have hx := (each 0 hzero).1
  have uniform (δ : R) (hδ : 0 < δ) :
      ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ r, 0 ≤ r → Q r (x - u n) ≤ δ := by
    have hfour : (0 : R) < 4 := by grind (ematch := 0)
    have hsmall := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hfour) hδ
    obtain ⟨N, hN⟩ := hq _ hsmall
    refine ⟨N, ?_⟩
    intro n hn r hr
    obtain ⟨J, hJ⟩ := (each r hr).2 _ hsmall
    let j := max N J
    have h₁ := hJ j (Nat.le_max_right _ _)
    have h₂ := le_trans (supremum _ (finiteSub _ _ (hu n) (hu j)) r hr)
      (hN n j hn (Nat.le_max_left _ _))
    calc
      _ = Q r ((x - u j) - (u n - u j)) := by rw [diffShift]
      _ ≤ 2 * Q r (x-u j) + 2 * Q r (u n-u j) :=
        triangle r hr _ _ (domSub _ _ hx (huD j)) (domSub _ _ (huD n) (huD j))
      _ ≤ 2 * (4⁻¹ * δ) + 2 * (4⁻¹ * δ) := double h₁ h₂
      _ = δ := by
        have hinv := Field.mul_inv_cancel (Preorder.ne_of_gt hfour)
        grind (ematch := 0) -linarith
  have hxF : finite x := by
    have hone : (0 : R) < 1 := by grind (ematch := 0)
    obtain ⟨N, hN⟩ := uniform 1 hone
    have hdiff := bounded _ (domSub _ _ hx (huD N)) 1 (hN N (Nat.le_refl N))
    have h := finiteSub _ _ (hu N) (finiteSub _ _ (finiteSub _ _ (hu N) (hu N)) hdiff)
    rwa [recover] at h
  refine ⟨hxF, ?_⟩
  intro δ hδ
  obtain ⟨N, hN⟩ := uniform δ hδ
  exact ⟨N, fun n hn => least _ (finiteSub _ _ hxF (hu n)) δ (hN n hn)⟩

#print axioms uniform_lower_bound
end NullCone.OrderedClock
