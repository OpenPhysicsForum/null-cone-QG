/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The Gibbs inequality and quantum Jensen for convex functions -/

@[expose] public section

noncomputable section

open Matrix

namespace Real

lemma gibbs_inequality {ι : Type*} [Fintype ι] (p q x : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (hq : ∀ k, 0 < q k) :
    ∑ k, p k * x k ≤ log (∑ k, q k * exp (x k)) + ∑ k, p k * log (p k / q k) := by
  set y : ι → ℝ := fun k => x k - log (p k / q k)
  have hjensen : exp (∑ k, p k * y k) ≤ ∑ k, p k * exp (y k) := by
    simpa [smul_eq_mul] using
      convexOn_exp.map_sum_le (t := Finset.univ) (w := p) (p := y) (fun k _ => hp k) hp1
        (fun k _ => Set.mem_univ _)
  have hterm : ∀ k, p k * exp (y k) ≤ q k * exp (x k) := by
    intro k
    rcases (hp k).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact (mul_pos (hq k) (exp_pos _)).le
    · simp only [y, exp_sub, exp_log (div_pos h (hq k))]
      apply le_of_eq
      field_simp
  have hle : exp (∑ k, p k * y k) ≤ ∑ k, q k * exp (x k) :=
    hjensen.trans (Finset.sum_le_sum fun k _ => hterm k)
  have hy : ∑ k, p k * y k = ∑ k, p k * x k - ∑ k, p k * log (p k / q k) := by
    simp only [y, mul_sub, Finset.sum_sub_distrib]
  have hlog := (le_log_iff_exp_le ((exp_pos _).trans_le hle)).2 hle
  linarith

end Real

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma re_dotProduct_sum_smul_mulVec {ι : Type*} [Fintype ι] (A : ι → Matrix n n ℂ)
    (c : ι → ℝ) (ψ : n → ℂ) :
    (star ψ ⬝ᵥ ((∑ k, (c k : ℂ) • A k) *ᵥ ψ)).re = ∑ k, c k * (star ψ ⬝ᵥ (A k *ᵥ ψ)).re := by
  have h : (∑ k, (c k : ℂ) • A k) *ᵥ ψ = ∑ k, (c k : ℂ) • (A k *ᵥ ψ) := by
    rw [← toLin'_apply, map_sum, LinearMap.sum_apply]
    simp [toLin'_apply, smul_mulVec]
  rw [h, dotProduct_sum, Complex.re_sum]
  simp [dotProduct_smul]

namespace IsHermitian

/-- Coefficients of ψ in the eigenbasis of the Hermitian matrix X (helper; no paper equation). -/
def eigenCoeff {X : Matrix n n ℂ} (hX : X.IsHermitian) (ψ : n → ℂ) : n → ℂ :=
  star (hX.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ

lemma dotProduct_cfc_mulVec {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ)
    (ψ : n → ℂ) :
    star ψ ⬝ᵥ (hX.cfc f *ᵥ ψ) =
      ((∑ i, ‖hX.eigenCoeff ψ i‖ ^ 2 * f (hX.eigenvalues i) : ℝ) : ℂ) := by
  have hw : star ψ ᵥ* (hX.eigenvectorUnitary : Matrix n n ℂ) = star (hX.eigenCoeff ψ) := by
    rw [eigenCoeff, Matrix.star_mulVec, ← star_eq_conjTranspose, star_star]
  rw [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, hw]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Function.comp_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← eigenCoeff, mul_left_comm, RCLike.star_def, RCLike.conj_mul, mul_comm]
  norm_cast

lemma sum_norm_eigenCoeff_sq {X : Matrix n n ℂ} (hX : X.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : ∑ i, ‖hX.eigenCoeff ψ i‖ ^ 2 = 1 := by
  have h1 : hX.cfc (fun _ => 1) = 1 := by
    rw [IsHermitian.cfc]
    convert map_one (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hX.eigenvectorUnitary)
    exact diagonal_one
  have h := hX.dotProduct_cfc_mulVec (fun _ => 1) ψ
  rw [h1, one_mulVec, hψ] at h
  have h2 := congrArg Complex.re h
  rw [Complex.one_re, Complex.ofReal_re] at h2
  simpa using h2.symm

lemma re_trace_mul_self_eq_sum_sq {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (trace (X * X)).re = ∑ i, hX.eigenvalues i ^ 2 := by
  have h : X * X = Unitary.conjStarAlgAut ℂ _ hX.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hX.eigenvalues) *
        diagonal (RCLike.ofReal ∘ hX.eigenvalues)) := by
    rw [map_mul, ← hX.spectral_theorem]
  rw [h, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

lemma map_inner_le_inner_cfc {X : Matrix n n ℂ} (hX : X.IsHermitian) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    f (star ψ ⬝ᵥ (X *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (_root_.cfc f X *ᵥ ψ)).re := by
  have hXid : X = hX.cfc id := hX.spectral_theorem
  have hlhs : star ψ ⬝ᵥ (X *ᵥ ψ) = star ψ ⬝ᵥ (hX.cfc id *ᵥ ψ) :=
    congrArg (fun M => star ψ ⬝ᵥ (M *ᵥ ψ)) hXid
  rw [hlhs, IsHermitian.cfc_eq hX, dotProduct_cfc_mulVec, dotProduct_cfc_mulVec,
    Complex.ofReal_re, Complex.ofReal_re]
  simpa [smul_eq_mul] using
    hf.map_sum_le (t := Finset.univ) (w := fun i => ‖hX.eigenCoeff ψ i‖ ^ 2)
      (p := hX.eigenvalues) (fun i _ => sq_nonneg _) (hX.sum_norm_eigenCoeff_sq hψ)
      (fun i _ => Set.mem_univ _)

lemma exp_inner_le_inner_cfc_exp {X : Matrix n n ℂ} (hX : X.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    Real.exp (star ψ ⬝ᵥ (X *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (_root_.cfc Real.exp X *ᵥ ψ)).re :=
  hX.map_inner_le_inner_cfc convexOn_exp hψ

lemma inner_le_log_inner_cfc_exp {X : Matrix n n ℂ} (hX : X.IsHermitian) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    (star ψ ⬝ᵥ (X *ᵥ ψ)).re ≤ Real.log (star ψ ⬝ᵥ (_root_.cfc Real.exp X *ᵥ ψ)).re := by
  have h := hX.exp_inner_le_inner_cfc_exp hψ
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).2 h

end IsHermitian

end Matrix

end
