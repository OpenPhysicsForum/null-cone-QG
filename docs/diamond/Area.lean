/- Scalar part of the ordered-clock area estimate. Lean 4.36, Init only. -/
namespace NullCone.Area
open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

/-- C030, after the corner Cauchy–Schwarz and focusing inequalities.
`a` is the integrated area radius and `π` is the circle constant. -/
theorem area_bound_of_clock {A a clock ℓ ε π : R} (hπ : 0 ≤ π) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hε : ε < 1) (hCS : a ^ 2 ≤ 4 * π * A)
    (hfocus : (1 - ε) * A ≤ clock * a) (hclock : clock ≤ ℓ) :
    A ≤ 4 * π * ℓ ^ 2 / (1 - ε) ^ 2 := by
  have hcap := OrderedAdd.sub_pos_iff.mpr hε
  rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _
    (OrderedRing.sq_pos (Preorder.ne_of_gt hcap))]
  have h := le_trans hfocus (OrderedRing.mul_le_mul_of_nonneg_right hclock ha)
  have hbase := OrderedRing.mul_nonneg (le_of_lt hcap) hA
  have hs : ((1 - ε) * A) * ((1 - ε) * A) ≤ (ℓ * a) * (ℓ * a) :=
    le_trans (OrderedRing.mul_le_mul_of_nonneg_right h hbase)
      (OrderedRing.mul_le_mul_of_nonneg_left h (le_trans hbase h))
  have hsq := OrderedRing.mul_le_mul_of_nonneg_left hCS
    (OrderedRing.sq_nonneg (a := ℓ))
  have hmul : A * (1 - ε) ^ 2 * A ≤ 4 * π * ℓ ^ 2 * A := by
    calc
      _ = ((1 - ε) * A) * ((1 - ε) * A) := by grind -linarith
      _ ≤ (ℓ * a) * (ℓ * a) := hs
      _ = ℓ ^ 2 * a ^ 2 := by grind -linarith
      _ ≤ ℓ ^ 2 * (4 * π * A) := hsq
      _ = _ := by grind -linarith
  rcases PartialOrder.le_iff_lt_or_eq.mp hA with hpos | hzero
  · exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp hmul
  · rw [← hzero, Semiring.zero_mul]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 4)
      hπ) OrderedRing.sq_nonneg

#print axioms area_bound_of_clock
end NullCone.Area
