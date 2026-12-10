/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Chandrasekaran2026.ForMathlib.GibbsJensen

/-! # A regulator-independent quantum radial bound -/

@[expose] public section

namespace GeneralRelativity
namespace CausalDiamond
namespace Radial
noncomputable section

open Matrix Real

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma regulated_radial_bound {ι : Type*} [Fintype ι] (Ξ : ι → Matrix n n ℂ)
    (hΞ : ∀ k, (Ξ k).IsHermitian) {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (p Δ : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (hΔ : ∀ k, 0 < Δ k) :
    ∑ k, p k * (star ψ ⬝ᵥ (Ξ k *ᵥ ψ)).re ≤
      log (∑ k, Δ k * (star ψ ⬝ᵥ (cfc Real.exp (Ξ k) *ᵥ ψ)).re) +
        ∑ k, p k * log (p k / Δ k) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hp1
  have hg := gibbs_inequality p Δ (fun k => (star ψ ⬝ᵥ (Ξ k *ᵥ ψ)).re) hp hp1 hΔ
  have hmono : ∑ k, Δ k * exp (star ψ ⬝ᵥ (Ξ k *ᵥ ψ)).re ≤
      ∑ k, Δ k * (star ψ ⬝ᵥ (cfc Real.exp (Ξ k) *ᵥ ψ)).re :=
    Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left ((hΞ k).exp_inner_le_inner_cfc_exp hψ) (hΔ k).le
  have hpos : 0 < ∑ k, Δ k * exp (star ψ ⬝ᵥ (Ξ k *ᵥ ψ)).re :=
    Finset.sum_pos (fun k _ => mul_pos (hΔ k) (exp_pos _)) hne
  have := log_le_log hpos hmono
  linarith

/-- Riemann sum ∑ₖ Δₖ exp(Ξₖ) of the v-integral of e^{Ξ_y(v)} in the clock, v3 eq. (5.4). -/
def clockIntegral {ι : Type*} [Fintype ι] (Ξ : ι → Matrix n n ℂ) (Δ : ι → ℝ) :
    Matrix n n ℂ :=
  ∑ k, (Δ k : ℂ) • cfc Real.exp (Ξ k)

/-- Average ∑ₖ pₖ Ξₖ of focusing operators Ξₖ, as Ξ_y(v) of v3 eq. (4.16), with weights pₖ. -/
def radialCost {ι : Type*} [Fintype ι] (Ξ : ι → Matrix n n ℂ) (p : ι → ℝ) : Matrix n n ℂ :=
  ∑ k, (p k : ℂ) • Ξ k

lemma radialCost_le_log_clockIntegral {ι : Type*} [Fintype ι] (Ξ : ι → Matrix n n ℂ)
    (hΞ : ∀ k, (Ξ k).IsHermitian) {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (p Δ : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (hΔ : ∀ k, 0 < Δ k) :
    (star ψ ⬝ᵥ (radialCost Ξ p *ᵥ ψ)).re ≤
      log (star ψ ⬝ᵥ (clockIntegral Ξ Δ *ᵥ ψ)).re + ∑ k, p k * log (p k / Δ k) := by
  rw [radialCost, clockIntegral, re_dotProduct_sum_smul_mulVec,
    re_dotProduct_sum_smul_mulVec]
  exact regulated_radial_bound Ξ hΞ hψ p Δ hp hp1 hΔ

end
end Radial
end CausalDiamond
end GeneralRelativity
