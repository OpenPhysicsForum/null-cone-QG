/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Chandrasekaran2026.ForMathlib.Dilogarithm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The graviton pair amplitude on a null cone -/

@[expose] public section

namespace GeneralRelativity
namespace CausalDiamond
noncomputable section

open Real Filter

/-- Mode variance (Δq_n)² = 1/(2 s n), with s = s_b; v3, text before eq. (4.35). -/
def modeVariance (s : ℝ) (n : ℕ) : ℝ := 1 / (2 * s * n)

/-- Pair term 2 (Δq_n)⁴ e^{-2in/s} of v1 eq. (4.33); its modulus c_n² enters v3 eq. (4.39). -/
def pairOverlap (s : ℝ) (n : ℕ) : ℂ :=
  2 * (modeVariance s n : ℂ) ^ 2 * Complex.exp (↑(-(2 * n / s)) * Complex.I)

lemma pairOverlap_succ {s : ℝ} (hs : 0 < s) (k : ℕ) :
    pairOverlap s (k + 1) = Complex.exp (↑(-(2 / s)) * Complex.I) ^ (k + 1) /
      ((k + 1 : ℕ) : ℂ) ^ 2 / (2 * s ^ 2) := by
  rw [pairOverlap, modeVariance, ← Complex.exp_nat_mul]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero
  push_cast at hk ⊢
  field_simp

lemma norm_phase (s : ℝ) : ‖Complex.exp (↑(-(2 / s)) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma summable_norm_pairOverlap {s : ℝ} (hs : 0 < s) :
    Summable fun k : ℕ => ‖pairOverlap s (k + 1)‖ := by
  simp_rw [pairOverlap_succ hs, norm_div _ (2 * (s : ℂ) ^ 2)]
  exact (Complex.summable_norm_dilog_term (norm_phase s).le).div_const _

lemma hasSum_pairOverlap_dilog {s : ℝ} (hs : 0 < s) :
    HasSum (fun k : ℕ => pairOverlap s (k + 1))
      (Complex.dilog (Complex.exp (↑(-(2 / s)) * Complex.I)) / (2 * s ^ 2)) := by
  simp_rw [pairOverlap_succ hs]
  exact (Complex.hasSum_dilog (norm_phase s).le).div_const _

lemma pairOverlap_at_inv_pi : ∑' k : ℕ, pairOverlap (1 / π) (k + 1) = π ^ 4 / 12 := by
  rw [(hasSum_pairOverlap_dilog (by positivity)).tsum_eq]
  have h : Complex.exp (↑(-(2 / (1 / π))) * Complex.I) = 1 := by
    rw [show (↑(-(2 / (1 / π))) * Complex.I : ℂ) = -(2 * π * Complex.I) by
        rw [div_div_eq_mul_div, div_one]; push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h, Complex.dilog_one]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp
  ring

lemma norm_pairOverlap_succ {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ‖pairOverlap s (k + 1)‖ = 1 / (2 * s ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  rw [pairOverlap_succ hs, norm_div, norm_div, norm_pow, norm_phase, norm_pow,
    Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs]
  norm_num
  ring

lemma norm_pairAmplitude_le {s : ℝ} (hs : 0 < s) :
    ‖∑' k : ℕ, pairOverlap s (k + 1)‖ ≤ π ^ 2 / (12 * s ^ 2) := by
  refine (norm_tsum_le_tsum_norm (summable_norm_pairOverlap hs)).trans (le_of_eq ?_)
  simp_rw [norm_pairOverlap_succ hs]
  rw [tsum_mul_left, Real.hasSum_one_div_succ_sq.tsum_eq]
  field_simp
  ring

/-- Truncated pair sum (g²/2) ∑_{n≤N} e^{-2ign}/n² of v1 eq. (4.34); cf. v3 eq. (4.40). -/
def truncatedPair (N : ℕ) (g : ℂ) : ℂ :=
  g ^ 2 / 2 * ∑ n ∈ Finset.Icc 1 N, Complex.exp (-2 * Complex.I * n * g) / (n : ℂ) ^ 2

lemma iteratedDeriv_sq_mul_cexp_zero (a : ℂ) (m : ℕ) :
    iteratedDeriv (m + 2) (fun g : ℂ => g ^ 2 * Complex.exp (a * g)) 0 =
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * a ^ m := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop), Finset.sum_eq_single 2]
  · rw [iteratedDeriv_fun_pow_zero, iteratedDeriv_cexp_const_mul, Nat.cast_choose_two]
    simp only [↓reduceIte, Nat.add_sub_cancel, mul_zero, Complex.exp_zero, mul_one,
      Nat.factorial_two]
    push_cast
    ring
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · simp

lemma taylorCoeff_truncatedPair (N m : ℕ) :
    iteratedDeriv (m + 2) (truncatedPair N) 0 / (m + 2).factorial =
      (-2 * Complex.I) ^ m / (2 * m.factorial) *
        ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ m / (n : ℂ) ^ 2 := by
  have e : truncatedPair N = fun g => ∑ n ∈ Finset.Icc 1 N,
      1 / (2 * (n : ℂ) ^ 2) * (g ^ 2 * Complex.exp (-2 * Complex.I * n * g)) := by
    funext g
    rw [truncatedPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e, iteratedDeriv_fun_sum fun n _ => by fun_prop, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_sq_mul_cexp_zero, Nat.factorial_succ,
    Nat.factorial_succ]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have h2 : (m : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
  push_cast
  field_simp
  ring

lemma cubicCoeff_truncatedPair (N : ℕ) :
    iteratedDeriv 3 (truncatedPair N) 0 / 6 = -Complex.I * (harmonic N : ℂ) := by
  have h := taylorCoeff_truncatedPair N 1
  norm_num [Nat.factorial] at h
  rw [h, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  push_cast
  field_simp

lemma norm_cubicCoeff_truncatedPair (N : ℕ) :
    ‖iteratedDeriv 3 (truncatedPair N) 0 / 6‖ = (harmonic N : ℝ) := by
  rw [cubicCoeff_truncatedPair, norm_mul, norm_neg, Complex.norm_I, one_mul,
    show ((harmonic N : ℚ) : ℂ) = ((harmonic N : ℝ) : ℂ) by simp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ?_]
  unfold harmonic
  positivity

lemma cubicCoeff_truncatedPair_le_log (N : ℕ) :
    ‖iteratedDeriv 3 (truncatedPair N) 0 / 6‖ ≤ 1 + Real.log N := by
  rw [norm_cubicCoeff_truncatedPair]
  exact harmonic_le_one_add_log N

lemma log_le_cubicCoeff_truncatedPair (N : ℕ) :
    Real.log (N + 1) ≤ ‖iteratedDeriv 3 (truncatedPair N) 0 / 6‖ := by
  rw [norm_cubicCoeff_truncatedPair]
  exact_mod_cast log_add_one_le_harmonic N

lemma tendsto_norm_cubicCoeff_truncatedPair :
    Tendsto (fun N : ℕ => ‖iteratedDeriv 3 (truncatedPair N) 0 / 6‖) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono log_le_cubicCoeff_truncatedPair hlog

lemma quarticCoeff_truncatedPair (N : ℕ) :
    iteratedDeriv 4 (truncatedPair N) 0 / 24 = -(N : ℂ) := by
  have h := taylorCoeff_truncatedPair N 2
  norm_num [Nat.factorial] at h
  rw [h, Finset.sum_congr rfl fun n hn => div_self (pow_ne_zero 2 (Nat.cast_ne_zero.mpr
    (by have := (Finset.mem_Icc.mp hn).1; omega)))]
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
  linear_combination (N : ℂ) * Complex.I_sq

lemma tendsto_norm_taylorCoeff_truncatedPair (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ => ‖iteratedDeriv (m + 2) (truncatedPair N) 0 / (m + 2).factorial‖)
      atTop atTop := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    simpa [Nat.factorial] using tendsto_norm_cubicCoeff_truncatedPair
  set c : ℝ := 2 ^ m / (2 * m.factorial) with hc
  have hc0 : 0 < c := by positivity
  refine tendsto_atTop_mono (fun N => ?_)
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
  rw [taylorCoeff_truncatedPair, norm_mul,
    show ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ m / (n : ℂ) ^ 2 =
      ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ m / (n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, norm_div, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_natCast, Complex.norm_ofNat]
  have hsum : (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ m / (n : ℝ) ^ 2 := by
    have hcard : (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ hn1 h
  rw [Real.norm_of_nonneg ((Nat.cast_nonneg N).trans hsum)]
  simp only [mul_one, hc] at *
  gcongr

lemma exists_mode_phase_far_from_one {g : ℝ} (hg : 0 < g) (hg' : g ≤ π / 6) :
    ∃ n : ℕ, 1 ≤ ‖Complex.exp (-2 * Complex.I * n * g) - 1‖ := by
  set n := ⌈π / (6 * g)⌉₊
  have e₀ : π / (6 * g) * g = π / 6 := by field_simp
  have h1 : π / 6 ≤ n * g := by
    calc π / 6 = π / (6 * g) * g := e₀.symm
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have h2 : n * g ≤ π / 3 := by
    have hc := Nat.ceil_lt_add_one (div_pos pi_pos (by positivity : 0 < 6 * g)).le
    calc (n : ℝ) * g ≤ (π / (6 * g) + 1) * g := by gcongr
      _ = π / 6 + g := by rw [add_mul, e₀, one_mul]
      _ ≤ π / 3 := by linarith
  refine ⟨n, ?_⟩
  have e : -2 * Complex.I * n * g = Complex.I * ((-(2 * n * g) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, show -(2 * n * g) / 2 = -(n * g) by ring,
    Real.sin_neg, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have hs : 1 / 2 ≤ Real.sin (n * g) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) h1
  rw [abs_of_pos (by linarith)]
  linarith

end
end CausalDiamond
end GeneralRelativity
