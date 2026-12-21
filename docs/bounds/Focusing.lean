/-!
# M06. Shear delays the affine clock

A single expanding generator at fixed final radius ρ. In coordinates on the
two-dimensional cut, the inverse conformal metric has entries (a,b; b,d)
and the derivative ∂_w q̄_AB has entries (p,r; r,s). The integrand
is w tr[(q̄⁻¹ ∂_w q̄)²]. The sign of this trace is proved here by completing
squares, without any trace-free assumption.

I v f denotes the integral of f from ε to v. The clock and focusing
formulas are those of main-defs.tex 157–174 and v5 main.tex 650–665.
The proof needs only integrability on the indicated intervals, the
integral of a constant, order preservation and exp(0) = 1.
-/

namespace NullCone.Focusing

open Std Lean.Grind

theorem shear_delays_affine_clock {R : Type u} [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (ε ρ : R) (hε : 0 ≤ ε) (hcap : ε ≤ 1) (hρ : 0 ≤ ρ)
    (a b d p r s : R → R)
    (hmetric : ∀ w, ε ≤ w → w ≤ 1 → 0 < a w ∧ 0 < a w * d w - (b w) ^ 2)
    (I : R → (R → R) → R) (integrable : R → (R → R) → Prop)
    (hconst : ∀ v, ε ≤ v → v ≤ 1 → ∀ c : R,
      integrable v (fun _ => c) ∧ I v (fun _ => c) = c * (v - ε))
    (hmono : ∀ v, ε ≤ v → v ≤ 1 → ∀ f g,
      integrable v f → integrable v g →
      (∀ w, ε ≤ w → w ≤ v → f w ≤ g w) → I v f ≤ I v g)
    (exp : R → R) (hexp : exp 0 = 1) (hexp_mono : ∀ x y, x ≤ y → exp x ≤ exp y) :
    let shearSq := fun w => (a w * p w + b w * r w) ^ 2 +
      2 * (a w * r w + b w * s w) * (b w * p w + d w * r w) +
      (b w * r w + d w * s w) ^ 2
    let density := fun w => w * shearSq w
    let Ξ := fun v => (1 / 8 : R) * I v density
    let clock := ρ * I 1 (fun v => exp (Ξ v))
    (∀ v, ε ≤ v → v ≤ 1 → integrable v density) →
    integrable 1 (fun v => exp (Ξ v)) →
    (∀ v, ε ≤ v → v ≤ 1 → 0 ≤ Ξ v) ∧ (1 - ε) * ρ ≤ clock := by
  intro shearSq density Ξ clock hfoc htime
  have hsq (w : R) (hw : ε ≤ w) (hw' : w ≤ 1) : 0 ≤ shearSq w := by
    obtain ⟨ha, hd⟩ := hmetric w hw hw'
    let Δ := a w * d w - (b w) ^ 2
    have hΔ : 0 ≤ Δ := le_of_lt hd
    have hid : (a w) ^ 2 * shearSq w =
        ((a w) ^ 2 * p w + 2 * a w * b w * r w + (b w) ^ 2 * s w) ^ 2 +
        2 * Δ * (a w * r w + b w * s w) ^ 2 + (Δ * s w) ^ 2 := by
      unfold shearSq Δ
      grind -linarith
    have hp := OrderedRing.sq_pos (Preorder.ne_of_gt ha)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
    rw [Semiring.mul_zero, hid]
    have hterm := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 2) hΔ)
      (OrderedRing.sq_nonneg (a := a w * r w + b w * s w))
    have hfirst := OrderedRing.sq_nonneg
      (a := (a w) ^ 2 * p w + 2 * a w * b w * r w + (b w) ^ 2 * s w)
    have hlast := OrderedRing.sq_nonneg (a := Δ * s w)
    simpa only [AddCommMonoid.zero_add] using
      OrderedAdd.add_le_add (OrderedAdd.add_le_add hfirst hterm) hlast
  have hΞ (v : R) (hv : ε ≤ v) (hv' : v ≤ 1) : 0 ≤ Ξ v := by
    obtain ⟨hok, hzero⟩ := hconst v hv hv' 0
    have h := hmono v hv hv' _ _ hok (hfoc v hv hv') fun w hw hw' =>
      OrderedRing.mul_nonneg (le_trans hε hw) (hsq w hw (le_trans hw' hv'))
    rw [hzero, Semiring.zero_mul] at h
    have heighth : 0 ≤ (1 / 8 : R) := by
      rw [Field.div_eq_mul_inv, Semiring.one_mul]
      exact Field.IsOrdered.inv_nonneg_iff.mpr (OrderedRing.ofNat_nonneg 8)
    exact OrderedRing.mul_nonneg heighth h
  refine ⟨hΞ, ?_⟩
  obtain ⟨hok, hone⟩ := hconst 1 hcap (le_refl _) 1
  have h := hmono 1 hcap (le_refl _) _ _ hok htime fun v hv hv' => by
    simpa only [hexp] using hexp_mono _ _ (hΞ v hv hv')
  rw [hone, Semiring.one_mul] at h
  rw [CommSemiring.mul_comm (1 - ε)]
  exact OrderedRing.mul_le_mul_of_nonneg_left h hρ

#print axioms shear_delays_affine_clock

end NullCone.Focusing
