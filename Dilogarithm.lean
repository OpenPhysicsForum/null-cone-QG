/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries

/-! # The dilogarithm on the closed unit disc -/

@[expose] public section

namespace Complex
noncomputable section

open Real

/-- Dilogarithm Li₂(z) = ∑_{k≥1} zᵏ/k² of v1 eq. (4.33); v3 keeps only Li₂(1) = π²/6, eq. (4.39). -/
def dilog (z : ℂ) : ℂ := ∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2

lemma summable_norm_dilog_term {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun k : ℕ => ‖z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
  have h : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  gcongr
  exact pow_le_one₀ (norm_nonneg _) hz

lemma hasSum_dilog {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ 2) (dilog z) :=
  (summable_norm_dilog_term hz).of_norm.hasSum

lemma _root_.Real.hasSum_one_div_succ_sq :
    HasSum (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  exact h

lemma dilog_one : dilog 1 = (π ^ 2 / 6 : ℝ) := by
  rw [dilog, ← Real.hasSum_one_div_succ_sq.tsum_eq, Complex.ofReal_tsum]
  simp

end
end Complex
