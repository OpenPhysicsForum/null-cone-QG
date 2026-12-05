/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-! # Logarithmic corrections to Schwarzschild black hole entropy -/

@[expose] public section

namespace GeneralRelativity
namespace Schwarzschild
noncomputable section

open Real

def heatKernelCoefficient : ℝ := 53 / 45

def clockExponent : ℝ := heatKernelCoefficient / (4 * π) ^ 2 * (8 * π * (8 * π)) * (1 / 2)

lemma clockExponent_eq : clockExponent = 106 / 45 := by
  have : π ≠ 0 := pi_ne_zero
  rw [clockExponent, heatKernelCoefficient]
  field_simp
  ring

def qOfExponent (p : ℝ) : ℝ := 2 * p / (2 * p + 1)

lemma qOfExponent_div {p : ℝ} (hp : 0 ≤ p) : qOfExponent p / (1 - qOfExponent p) = 2 * p := by
  have h : 2 * p + 1 ≠ 0 := by positivity
  rw [qOfExponent, one_sub_div h]
  field_simp
  ring

lemma fixedMassCoefficient_qOfExponent {κ : ℝ} (hκ : 0 ≤ κ) :
    qOfExponent (κ + 1 / 2) / (2 * (1 - qOfExponent (κ + 1 / 2))) - 1 / 2 = κ := by
  rw [mul_comm, ← div_div, qOfExponent_div (by positivity)]
  ring

lemma q_eq : qOfExponent (clockExponent + 1 / 2) = 257 / 302 := by
  rw [clockExponent_eq, qOfExponent]
  norm_num

lemma entropyCoefficient_eq :
    qOfExponent (clockExponent + 1 / 2) / (2 * (1 - qOfExponent (clockExponent + 1 / 2))) =
      257 / 90 := by
  rw [q_eq]
  norm_num

lemma fixedMassCoefficient_eq :
    qOfExponent (clockExponent + 1 / 2) / (2 * (1 - qOfExponent (clockExponent + 1 / 2)))
      - 1 / 2 = 106 / 45 := by
  rw [fixedMassCoefficient_qOfExponent (by rw [clockExponent_eq]; norm_num), clockExponent_eq]

def senLocalCoefficient : ℝ := 424 / 90

lemma fixedMassCoefficient_eq_sen :
    2 * (qOfExponent (clockExponent + 1 / 2) /
      (2 * (1 - qOfExponent (clockExponent + 1 / 2))) - 1 / 2) = senLocalCoefficient := by
  rw [fixedMassCoefficient_eq, senLocalCoefficient]
  norm_num

def areaMoment (p r : ℝ) : ℝ := ∫ a in (0 : ℝ)..1, p * a ^ (r + p - 1)

lemma areaMoment_eq {p r : ℝ} (hp : 0 < p) (hr : 0 < r + p) : areaMoment p r = p / (r + p) := by
  rw [areaMoment, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow,
    zero_rpow hr.ne', sub_zero]
  field_simp

lemma areaLaw_moments_consistent {p : ℝ} (hp : 0 < p) :
    areaMoment p (1 / 2) = qOfExponent p ∧
      areaMoment p (1 / 2) = 2 * areaMoment p 1 / (1 + areaMoment p 1) := by
  rw [areaMoment_eq hp (by linarith), areaMoment_eq hp (by linarith), qOfExponent]
  have h1 : p + 1 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

lemma areaMoment_one_at_exponent : areaMoment (clockExponent + 1 / 2) 1 = 257 / 347 := by
  rw [areaMoment_eq (by rw [clockExponent_eq]; norm_num) (by rw [clockExponent_eq]; norm_num),
    clockExponent_eq]
  norm_num

def fixedMassCoefficientOf (κ μ : ℝ) : ℝ :=
  qOfExponent (κ + 1 - μ) / (2 * (1 - qOfExponent (κ + 1 - μ))) - 1 / 2

lemma fixedMassCoefficientOf_half (κ : ℝ) :
    fixedMassCoefficientOf κ (1 / 2) =
      qOfExponent (κ + 1 / 2) / (2 * (1 - qOfExponent (κ + 1 / 2))) - 1 / 2 := by
  rw [fixedMassCoefficientOf, show κ + 1 - 1 / 2 = κ + 1 / 2 by ring]

lemma fixedMassCoefficientOf_eq {κ μ : ℝ} (h : 0 ≤ κ + 1 - μ) :
    fixedMassCoefficientOf κ μ = κ + 1 / 2 - μ := by
  have h1 : 2 * (κ + 1 - μ) + 1 ≠ 0 := by linarith
  unfold fixedMassCoefficientOf qOfExponent
  rw [show 1 - 2 * (κ + 1 - μ) / (2 * (κ + 1 - μ) + 1) = 1 / (2 * (κ + 1 - μ) + 1) by
    field_simp; ring]
  field_simp
  ring

lemma fixedMassCoefficientOf_eq_iff {κ μ : ℝ} (h : 0 ≤ κ + 1 - μ) :
    fixedMassCoefficientOf κ μ = κ ↔ μ = 1 / 2 := by
  rw [fixedMassCoefficientOf_eq h]
  constructor <;> intro h <;> linarith

lemma integral_window (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ s, exp (-(s - c) ^ 2 / (2 * σ ^ 2)) = sqrt (2 * π * σ ^ 2) := by
  rw [MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
    (fun a => exp (-a ^ 2 / (2 * σ ^ 2))) c]
  have e1 : (fun a : ℝ => exp (-a ^ 2 / (2 * σ ^ 2))) =
      fun x => exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
    ext x; congr 1; ring
  rw [e1, integral_gaussian]
  congr 1
  field_simp

lemma integral_window_areaScaling (c : ℝ) {s_b μ : ℝ} (hs : 0 < s_b) :
    ∫ s, exp (-(s - c) ^ 2 / (2 * (2 * s_b ^ (2 * μ)))) = sqrt (4 * π) * s_b ^ μ := by
  have hσ : 0 < sqrt (2 * s_b ^ (2 * μ)) := sqrt_pos.2 (by positivity)
  have h := integral_window c hσ
  rw [sq_sqrt (by positivity)] at h
  rw [h, show 2 * π * (2 * s_b ^ (2 * μ)) = (4 * π) * (s_b ^ μ) ^ 2 by
    rw [← rpow_natCast, ← rpow_mul hs.le]; push_cast; ring_nf]
  rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]

end
end Schwarzschild
end GeneralRelativity
