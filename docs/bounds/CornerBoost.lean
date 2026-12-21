/-!
C008. Contract the full reduced cone form of C007 with a frame boost.
Use Ω(variation, boost) for the Hamiltonian variation, as in v5 line 724.
The independent frame rapidity changes by η. Geometric normals, the
angular embedding and intrinsic data are fixed in this variation.

At fixed angular labels, a tangent carries the first variations of the
area density μ and of Γ. For a field-independent smearing η the variation
of ∫η μ is ∫η δμ by linearity. The hypotheses below are on the one-forms
and two-forms entering C007, before contracting the symplectic form.
-/
namespace NullCone.Corner
open Std Lean.Grind

theorem normal_boost_charge
    {R : Type u} [Field R] {Y : Type v} {T : Type w}
    (π G : R) (integral : (Y → R) → R)
    (integrable : (Y → R) → Prop)
    (scale : ∀ (c : R) f, integrable f →
       integral (fun y => f y / c) = integral f / c)
    (μ : Y → R) (dμ α dJ dΓ Υ : T → Y → R)
    (dα dΥ : T → T → Y → R)
    (area_ok : integrable μ) (variation_ok : ∀ X, integrable (dμ X))
    (η : Y → R) (boost : T) (rapidity : ∀ y, dΓ boost y = η y)
    (area_fixed : ∀ y, dμ boost y = 0)
    (rad : ∀ y, α boost y = 0 ∧ dJ boost y = 0)
    (normals : ∀ y, Υ boost y = 0)
    (geometric : ∀ X y, dα X boost y = 0 ∧ dΥ X boost y = 0) :
    let c := 8 * π * G
    let K := fun y => μ y / c
    let dK := fun X y => dμ X y / c
    let θ := fun X y => α X y - 2 * dJ X y + dΓ X y + Υ X y
    let Θ := fun X => integral (fun y => K y * θ X y)
    let ω := fun X Z y => K y * dα X Z y + K y * dΥ X Z y +
        (dK X y * θ Z y - dK Z y * θ X y)
    let Ω := fun X Z => integral (ω X Z)
    (∀ X y, ω X boost y = dK X y * η y) ∧
    Θ boost = integral (fun y => K y * η y) ∧
    (∀ X, Ω X boost = integral (fun y => dK X y * η y)) ∧
    ((∀ y, η y = 1) →
      Θ boost = integral μ / c ∧ ∀ X, Ω X boost = integral (dμ X) / c) := by
  intro c K dK θ Θ ω Ω
  have hθ (y : Y) : θ boost y = η y := by
    unfold θ
    rw [(rad y).1, (rad y).2, rapidity, normals]
    grind only
  have hω (X : T) (y : Y) : ω X boost y = dK X y * η y := by
    unfold ω
    rw [(geometric X y).1, (geometric X y).2, hθ]
    have hzero : dK boost y = 0 := by
      unfold dK
      rw [area_fixed, Field.div_eq_mul_inv, Semiring.zero_mul]
    rw [hzero]
    grind only
  have generator : Θ boost = integral (fun y => K y * η y) :=
    congrArg integral (funext fun y => congrArg (K y * ·) (hθ y))
  have variation (X : T) : Ω X boost = integral (fun y => dK X y * η y) :=
    congrArg integral (funext (hω X))
  refine ⟨hω, generator, variation, ?_⟩
  intro uniform
  constructor
  · rw [generator]
    simp only [uniform, Semiring.mul_one]
    exact scale c μ area_ok
  · intro X
    rw [variation]
    simp only [uniform, Semiring.mul_one]
    exact scale c (dμ X) (variation_ok X)

#print axioms normal_boost_charge
end NullCone.Corner
