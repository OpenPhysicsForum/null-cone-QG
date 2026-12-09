/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Area binning and finite-resolution boosts -/

@[expose] public section

namespace GeneralRelativity
namespace CausalDiamond
namespace AreaBinning

open Complex

lemma norm_boostPhase_sub_le {s m η L δ : ℝ} (hsm : |s - m| ≤ δ / 2) (hη : |η| ≤ L) :
    ‖exp (I * ↑(η * s / (2 * Real.pi))) - exp (I * ↑(η * m / (2 * Real.pi)))‖ ≤
      L * δ / (4 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : exp (I * ↑(η * s / (2 * Real.pi))) - exp (I * ↑(η * m / (2 * Real.pi))) =
      exp (I * ↑(η * m / (2 * Real.pi))) * (exp (I * ↑(η * (s - m) / (2 * Real.pi))) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    push_cast
    ring
  rw [key, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hδ : 0 ≤ δ := by linarith [abs_nonneg (s - m)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_nonneg η, abs_nonneg (s - m),
    mul_le_mul hη hsm (abs_nonneg _) (by linarith [abs_nonneg η])]

end AreaBinning
end CausalDiamond
end GeneralRelativity
