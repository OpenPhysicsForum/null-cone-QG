/-!
# Integrating the radius field (N82)

H is a Hilbert space over scalars K. The real part of the inner product
is ip, the squared norm is sq. V integrates vector fields and I integrates
real functions. L2 and L1 mean square integrable and integrable respectively.
The integral laws below apply on a finite measure space. In particular, hCS
is Cauchy–Schwarz against the constant function one for any L² field.

For positive radii, ⟨x,ρx⟩ = ‖√ρ x‖², so a zero diagonal implies ρx = 0.
All field identities are almost everywhere for the specified vectors.
The two Hilbert space inputs at the end are orthogonal decomposition for the
closure of a linear range and existence of a bounded positive square root.
The inverse B is used only on the range of that square root.
Lean 4.36, Init only.
-/
namespace NullCone.Area
open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]

/-- N82 from N80. Density is expressed in the squared norm. -/
theorem integrated_radius
    {Y : Type v} {K : Type w} {H : Type t} [Zero H] [Add H] [Sub H] [SMul K H]
    (ip : H → H → R) (sq : H → R)
    (hsq : ∀ x, ip x x = sq x ∧ (sq x = 0 ↔ x = 0))
    (hip : ∀ x, ip x 0 = 0)
    (hsub : ∀ x y : H, x - y = 0 ↔ x = y) (hadd : ∀ x : H, x + 0 = x)
    (AE : (Y → Prop) → Prop)
    (hae : ∀ p q, AE p → (∀ y, p y → q y) → AE q)
    (hand : ∀ p q, AE p → AE q → AE (fun y => p y ∧ q y))
    (L1 : (Y → R) → Prop) (L2 : (Y → H) → Prop)
    (I : (Y → R) → R) (V : (Y → H) → H)
    (hVsub : ∀ f g h, L2 f → L2 g → L2 h →
      AE (fun y => h y = f y - g y) → V h = V f - V g)
    (hVscale : ∀ (c : K) f g, L2 f → L2 g →
      AE (fun y => g y = c • f y) → V g = c • V f)
    (hleft : ∀ x f, L2 f → L1 (fun y => ip x (f y)) ∧ ip x (V f) = I (fun y => ip x (f y)))
    (hright : ∀ x f, L2 f → L1 (fun y => ip (f y) x) ∧ ip (V f) x = I (fun y => ip (f y) x))
    (hcongr : ∀ f g, L1 f → L1 g → AE (fun y => f y = g y) → I f = I g)
    (hpositive : ∀ f, L1 f → AE (fun y => 0 ≤ f y) →
      0 ≤ I f ∧ (I f = 0 ↔ AE (fun y => f y = 0)))
    (hCS : ∀ f, L2 f → L1 (fun y => sq (f y)) ∧
      sq (V f) ≤ I (fun _ => 1) * I (fun y => sq (f y)))
    {A π : R} (hA : 0 < A) (hμ : I (fun _ => 1) = 4 * π)
    (ρ : Y → H → H)
    (hρsub : ∀ x z, AE (fun y => ρ y (x - z) = ρ y x - ρ y z))
    (hρscale : ∀ (c : K) x, AE (fun y => ρ y (c • x) = c • ρ y x))
    (hρsym : ∀ x z, AE (fun y => ip (ρ y x) z = ip x (ρ y z)))
    (hρpos : ∀ x, AE (fun y => 0 ≤ ip x (ρ y x) ∧ (ip x (ρ y x) = 0 → ρ y x = 0)))
    (n80 : ∀ x, L2 (fun y => ρ y x) ∧ I (fun y => sq (ρ y x)) = A * sq x)
    (hdecomp : ∀ T : H → H,
      (∀ x z, T (x - z) = T x - T z) → (∀ (c : K) x, T (c • x) = c • T x) →
      ∀ x, ∃ u w : H, x = u + w ∧ (∀ v, ip (T v) w = 0) ∧
        ∀ δ : R, 0 < δ → ∃ v, sq (u - T v) < δ)
    (hsqrt : ∀ T : H → H,
      (∀ x z, T (x - z) = T x - T z) → (∀ (c : K) x, T (c • x) = c • T x) →
      (∀ x z, ip (T x) z = ip x (T z)) → (∀ x, 0 ≤ ip x (T x)) →
      (∃ C : R, ∀ x, sq (T x) ≤ C * sq x) →
      ∃ S : H → H, (∀ x, S (S x) = T x) ∧
        (∀ x z, S (x - z) = S x - S z) ∧ (∀ (c : K) x, S (c • x) = c • S x) ∧
        (∀ x z, ip (S x) z = ip x (S z)) ∧ (∀ x, 0 ≤ ip x (S x))) :
    let a := fun x => V (fun y => ρ y x)
    (∀ x z, a (x - z) = a x - a z) ∧
    (∀ (c : K) x, a (c • x) = c • a x) ∧
    (∀ x z, ip (a x) z = ip x (a z)) ∧ (∀ x, 0 ≤ ip x (a x)) ∧
    Function.Injective a ∧ (∀ x, sq (a x) ≤ 4 * π * A * sq x) ∧
    ∃ S B : H → H, (∀ x, S (S x) = a x) ∧
      (∀ x z, S (x - z) = S x - S z) ∧ (∀ (c : K) x, S (c • x) = c • S x) ∧
      (∀ x z, ip (S x) z = ip x (S z)) ∧
      (∀ x, 0 ≤ ip x (S x)) ∧ (∀ z, B (S z) = z) ∧
      (∀ x δ, 0 < δ → ∃ z, sq (x - S z) < δ) ∧
      ∀ x, (∃ z, S z = x) → I (fun y => sq (ρ y (B x))) = A * sq (B x) := by
  intro a
  have sub (x z) : a (x - z) = a x - a z :=
    hVsub _ _ _ (n80 x).1 (n80 z).1 (n80 _).1 (hρsub x z)
  have scale (c : K) (x) : a (c • x) = c • a x :=
    hVscale c _ _ (n80 x).1 (n80 _).1 (hρscale c x)
  have sym (x z) : ip (a x) z = ip x (a z) := by
    have h₁ := hright z _ (n80 x).1
    have h₂ := hleft x _ (n80 z).1
    exact h₁.2.trans ((hcongr _ _ h₁.1 h₂.1 (hρsym x z)).trans h₂.2.symm)
  have diag (x) : 0 ≤ ip x (a x) ∧ (ip x (a x) = 0 → x = 0) := by
    have h := hleft x _ (n80 x).1
    have hpos := hpositive _ h.1 (hae _ _ (hρpos x) (fun _ h => h.1))
    unfold a
    rw [h.2]
    refine ⟨hpos.1, ?_⟩
    intro hz
    have null := hand _ _ (hρpos x) (hpos.2.mp hz)
    have hzero : AE (fun y => sq (ρ y x) = 0) :=
      hae _ _ null (fun _ h => (hsq _).2.mpr (h.1.2 h.2))
    have hI := hpositive _ (hCS _ (n80 x).1).1
      (hae _ _ hzero (fun _ h => le_of_eq h.symm))
    have heq := hI.2.mpr hzero
    rw [(n80 x).2] at heq
    apply (hsq x).2.mp
    have hInv := Field.inv_mul_cancel (Preorder.ne_of_gt hA)
    calc
      sq x = A⁻¹ * (A * sq x) := by rw [← Semiring.mul_assoc, hInv, Semiring.one_mul]
      _ = 0 := by rw [heq, Semiring.mul_zero]
  have hn (x) : a x = 0 → x = 0 := fun h => (diag x).2 (by rw [h, hip])
  have inj : Function.Injective a := by
    intro x z h
    exact (hsub x z).mp (hn (x - z) (by rw [sub]; exact (hsub _ _).mpr h))
  have bound (x) : sq (a x) ≤ 4 * π * A * sq x := by
    have h := (hCS _ (n80 x).1).2
    rw [hμ, (n80 x).2, ← Semiring.mul_assoc] at h
    exact h
  have pos (x) := (diag x).1
  obtain ⟨S, hS, subS, scaleS, symS, posS⟩ := hsqrt a sub scale sym pos ⟨_, bound⟩
  have injS : Function.Injective S := by
    intro x z h
    exact inj (by rw [← hS x, ← hS z, h])
  classical
  let B (x : H) := if h : ∃ z, S z = x then Classical.choose h else 0
  have left (z) : B (S z) = z := by
    have h : ∃ v, S v = S z := ⟨z, rfl⟩
    unfold B
    rw [dite_eq_left h]
    exact injS (Classical.choose_spec h)
  refine ⟨sub, scale, sym, pos, inj, bound, S, B, hS, subS, scaleS, symS, posS, left, ?_,
    fun x _ => (n80 (B x)).2⟩
  intro x δ hδ
  obtain ⟨u, w, hsum, orth, close⟩ := hdecomp a sub scale x
  have hw : w = 0 := hn w ((hsq _).2.mp (by
    rw [← (hsq _).1, ← sym, orth]))
  rw [hw, hadd] at hsum
  obtain ⟨v, hv⟩ := close δ hδ
  exact ⟨S v, by rw [hS, hsum]; exact hv⟩

#print axioms integrated_radius
end NullCone.Area
