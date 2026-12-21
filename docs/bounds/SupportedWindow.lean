/-!
# From a supported clock to an area bound (N84)

Use the direct integral over sectors s, with A(s) ≥ 0 and r(s) = √(A(s)/(4π)).
For a section x, P(s)x(s) is the spectral projection on [0, ℓ] of the clock
on its form support, applied after projecting onto that support. Its norm
squared is m(s). The global quadratic forms of P and PÂP are then ∫m and ∫Am.
For any given section one may restrict the base to a conull set on which
the pointwise laws below hold.

The spectral theorem supplies domain membership and positivity of each
affine spectral multiplier a t + b on [0, ℓ]. The only integration laws used
are domination for nonnegative measurable functions and constant scaling.
The clock estimate is N83. We derive exclusion of larger areas, integrability
of the second moment (Px is in Dom Â), and the quadratic-form inequality.
Lean 4.36, Init only.
-/
namespace NullCone.Area
open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

/-- N84. The clock domain need not be dense in the ambient sector. -/
theorem supported_window_area_bound
    {S : Type v} {V : S → Type w} [∀ s, Zero (V s)]
    {π ε ℓ : R} (hπ : 0 < π) (hε : ε < 1) (hℓ : 0 ≤ ℓ)
    (A r : S → R) (hA : ∀ s, 0 ≤ A s)
    (hr : ∀ s, 0 ≤ r s ∧ 4 * π * r s ^ 2 = A s)
    (sq Q : (s : S) → V s → R) (dom : (s : S) → V s → Prop)
    (P : (s : S) → V s → V s)
    (hnorm : ∀ s y, 0 ≤ sq s y ∧ (sq s y = 0 → y = 0))
    (n83 : ∀ s y, 0 < A s → dom s y → (1 - ε) * r s * sq s y ≤ Q s y)
    (hdom : ∀ s y, 0 < A s → dom s (P s y))
    (hspectral : ∀ s y, 0 < A s → ∀ a b : R,
      (∀ t : R, 0 ≤ t → t ≤ ℓ → 0 ≤ a * t + b) →
      0 ≤ a * Q s (P s y) + b * sq s (P s y))
    (Measurable Integrable : (S → R) → Prop) (I : (S → R) → R)
    (hscale : ∀ c f, Integrable f →
      Integrable (fun s => c * f s) ∧ I (fun s => c * f s) = c * I f)
    (hmono : ∀ f g, Measurable f → Integrable g →
      (∀ s, 0 ≤ f s ∧ f s ≤ g s) → Integrable f ∧ 0 ≤ I f ∧ I f ≤ I g)
    (x : (s : S) → V s)
    (hm : Integrable (fun s => sq s (P s (x s))))
    (hfirst : Measurable (fun s => A s * sq s (P s (x s))))
    (hsecond : Measurable (fun s => A s ^ 2 * sq s (P s (x s)))) :
    let C := 4 * π * ℓ ^ 2 / (1 - ε) ^ 2
    let m := fun s => sq s (P s (x s))
    (∀ s, C < A s → P s (x s) = 0) ∧
    Integrable (fun s => A s ^ 2 * m s) ∧
    Integrable (fun s => A s * m s) ∧
    0 ≤ I (fun s => A s * m s) ∧ I (fun s => A s * m s) ≤ C * I m := by
  intro C m
  have hcap := OrderedAdd.sub_pos_iff.mpr hε
  have hd := OrderedRing.sq_pos (Preorder.ne_of_gt hcap)
  have h4π := OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 4) (le_of_lt hπ)
  have hC : 0 ≤ C := by
    unfold C
    rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hd, Semiring.zero_mul]
    exact OrderedRing.mul_nonneg h4π OrderedRing.sq_nonneg
  have hm0 (s : S) : 0 ≤ m s := (hnorm s _).1
  have small (s : S) (hs : 0 < m s) : A s ≤ C := by
    rcases PartialOrder.le_iff_lt_or_eq.mp (hA s) with hpos | hz
    · have htop : Q s (P s (x s)) ≤ ℓ * m s := by
        have ht := hspectral s (x s) hpos (-1) ℓ (by
          intro t _ h
          rw [show (-1 : R) * t + ℓ = ℓ - t by grind]
          exact OrderedAdd.sub_nonneg_iff.mpr h)
        rw [show (-1 : R) * Q s (P s (x s)) + ℓ * m s =
          ℓ * m s - Q s (P s (x s)) by grind] at ht
        exact OrderedAdd.sub_nonneg_iff.mp ht
      have h := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hs).mp
        (le_trans (n83 s _ hpos (hdom s (x s) hpos)) htop)
      have hbase := OrderedRing.mul_nonneg (le_of_lt hcap) (hr s).1
      have hsquare : ((1 - ε) * r s) * ((1 - ε) * r s) ≤ ℓ * ℓ :=
        le_trans (OrderedRing.mul_le_mul_of_nonneg_right h hbase)
          (OrderedRing.mul_le_mul_of_nonneg_left h hℓ)
      unfold C
      rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hd]
      calc
        _ = 4 * π * (((1 - ε) * r s) * ((1 - ε) * r s)) := by
          rw [← (hr s).2]
          grind -linarith
        _ ≤ 4 * π * (ℓ * ℓ) := OrderedRing.mul_le_mul_of_nonneg_left hsquare h4π
        _ = _ := by grind -linarith
    · rw [← hz]
      exact hC
  have hpoint (s : S) : 0 ≤ A s * m s ∧ A s * m s ≤ C * m s := by
    refine ⟨OrderedRing.mul_nonneg (hA s) (hm0 s), ?_⟩
    rcases PartialOrder.le_iff_lt_or_eq.mp (hm0 s) with hs | hz
    · exact OrderedRing.mul_le_mul_of_nonneg_right (small s hs) (hm0 s)
    · rw [← hz, Semiring.mul_zero, Semiring.mul_zero]
      exact le_refl _
  have hpoint2 (s : S) : 0 ≤ A s ^ 2 * m s ∧ A s ^ 2 * m s ≤ C ^ 2 * m s := by
    refine ⟨OrderedRing.mul_nonneg OrderedRing.sq_nonneg (hm0 s), ?_⟩
    calc
      _ = A s * (A s * m s) := by grind -linarith
      _ ≤ A s * (C * m s) := OrderedRing.mul_le_mul_of_nonneg_left (hpoint s).2 (hA s)
      _ = C * (A s * m s) := by grind -linarith
      _ ≤ C * (C * m s) := OrderedRing.mul_le_mul_of_nonneg_left (hpoint s).2 hC
      _ = _ := by grind -linarith
  have hi := hmono _ _ hfirst (hscale C m hm).1 hpoint
  refine ⟨?_, (hmono _ _ hsecond (hscale (C ^ 2) m hm).1 hpoint2).1,
    hi.1, hi.2.1, le_trans hi.2.2 (le_of_eq (hscale C m hm).2)⟩
  intro s hs
  apply (hnorm s _).2
  rcases PartialOrder.le_iff_lt_or_eq.mp (hm0 s) with hpos | hz
  · have h := small s hpos
    grind only
  · exact hz.symm

#print axioms supported_window_area_bound
end NullCone.Area
