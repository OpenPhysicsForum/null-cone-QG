/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Chandrasekaran2026.ForMathlib.GibbsJensen

/-! # The two-copy purity bound -/

@[expose] public section

namespace GeneralRelativity
namespace CausalDiamond
namespace TwoCopyPurity
noncomputable section

open Matrix

lemma sum_sq_div_sq_sum_le {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℝ) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ i, c ≤ lam i) (hhi : ∀ i, lam i ≤ 1) :
    (∑ i, lam i ^ 2) / (∑ i, lam i) ^ 2 ≤ 1 / (c * N) := by
  have hcN : 0 < c * N := mul_pos hc (by exact_mod_cast hN)
  have hS : c * N ≤ ∑ i, lam i := by
    calc c * N = ∑ _i : Fin N, c := by simp [mul_comm]
      _ ≤ ∑ i, lam i := Finset.sum_le_sum fun i _ => hlo i
  have hSpos : 0 < ∑ i, lam i := lt_of_lt_of_le hcN hS
  have hsq : ∑ i, lam i ^ 2 ≤ ∑ i, lam i := Finset.sum_le_sum fun i _ => by
    have h0 : 0 ≤ lam i := hc.le.trans (hlo i)
    nlinarith [hhi i]
  rw [div_le_div_iff₀ (by positivity) hcN, one_mul]
  calc (∑ i, lam i ^ 2) * (c * N) ≤ (∑ i, lam i) * (∑ i, lam i) :=
        mul_le_mul hsq hS hcN.le hSpos.le
    _ = (∑ i, lam i) ^ 2 := by ring

lemma purity_le {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ i, c ≤ hA.eigenvalues i) (hhi : ∀ i, hA.eigenvalues i ≤ 1) :
    (trace (A * A)).re / (trace A).re ^ 2 ≤ 1 / (c * N) := by
  rw [hA.re_trace_mul_self_eq_sum_sq, hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  simpa using sum_sq_div_sq_sum_le hN _ hc hlo hhi

lemma natCast_le_of_purity_le {N : ℕ} {c r p : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hp : p ≤ 1 / (c * N)) (hrp : r ≤ p) : (N : ℝ) ≤ 1 / (c * r) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero]
    positivity
  have hN : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [le_div_iff₀ (mul_pos hc hr)]
  have h1 : r * (c * N) ≤ 1 := by
    have := hrp.trans hp
    rwa [le_div_iff₀ (mul_pos hc hN)] at this
  linarith

lemma dim_le_of_purity_ge {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hlo : ∀ i, c ≤ hA.eigenvalues i) (hhi : ∀ i, hA.eigenvalues i ≤ 1)
    (hpur : r ≤ (trace (A * A)).re / (trace A).re ^ 2) : (N : ℝ) ≤ 1 / (c * r) :=
  natCast_le_of_purity_le hc hr (purity_le hN hA hc hlo hhi) hpur

lemma not_exists_uniform_purity_bound {N : ℕ → ℕ} (hN : ∀ M : ℕ, ∃ k, M < N k)
    {p : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hp : ∀ k, p k ≤ 1 / (c * N k)) :
    ¬ ∃ r > 0, ∀ k, r ≤ p k := by
  rintro ⟨r, hr, hrp⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (c * r))
  obtain ⟨k, hk⟩ := hN M
  have h1 := natCast_le_of_purity_le hc hr (hp k) (hrp k)
  have h2 : (M : ℝ) < N k := by exact_mod_cast hk
  linarith

end
end TwoCopyPurity
end CausalDiamond
end GeneralRelativity
