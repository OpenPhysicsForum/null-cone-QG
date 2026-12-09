/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Chandrasekaran2026.ForMathlib.ProbabilisticTheory.TraceClassBounds

/-! # The gravitational clock of a JT gravity causal diamond -/

@[expose] public section

namespace GeneralRelativity
namespace JTGravity
noncomputable section

open Real

/-- JT clock reading u_*(w) at width w, with L = L_AdS and λ_c = εw/2; v3 eq. (2.4c). -/
def clockReading (L ε w : ℝ) : ℝ :=
  L * (sinh (w / (2 * L)) - sinh (ε * w / (2 * L))) / cosh (ε * w / (2 * L))

lemma clockReading_zero (L ε : ℝ) : clockReading L ε 0 = 0 := by
  simp [clockReading]

/-- The clock reading of v3 eq. (2.4c) in units of L, at x = w/(2L); see `clockReading_eq`. -/
def unitClockReading (ε x : ℝ) : ℝ := (sinh x - sinh (ε * x)) / cosh (ε * x)

lemma clockReading_eq (L ε w : ℝ) :
    clockReading L ε w = L * unitClockReading ε (w / (2 * L)) := by
  simp only [clockReading, unitClockReading, mul_div_assoc']

lemma hasDerivAt_unitClockReading (ε x : ℝ) :
    HasDerivAt (unitClockReading ε)
      ((cosh x * cosh (ε * x) - ε * (sinh x * sinh (ε * x)) - ε) / cosh (ε * x) ^ 2) x := by
  have hc : cosh (ε * x) ≠ 0 := (cosh_pos _).ne'
  have hn : HasDerivAt (fun x => sinh x - sinh (ε * x)) (cosh x - cosh (ε * x) * ε) x :=
    (hasDerivAt_sinh x).sub (((hasDerivAt_id x).const_mul ε).sinh.congr_deriv (by simp))
  have hd : HasDerivAt (fun x => cosh (ε * x)) (sinh (ε * x) * ε) x :=
    ((hasDerivAt_id x).const_mul ε).cosh.congr_deriv (by simp)
  have h1 : cosh (ε * x) ^ 2 - sinh (ε * x) ^ 2 = 1 := cosh_sq_sub_sinh_sq _
  convert hn.div hd hc using 1
  · rfl
  · congr 1
    linear_combination ε * h1

lemma unitClockReading_deriv_num_pos {ε x : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hx : 0 < x) :
    0 < cosh x * cosh (ε * x) - ε * (sinh x * sinh (ε * x)) - ε := by
  have hs : 0 < sinh x * sinh (ε * x) :=
    mul_pos (sinh_pos_iff.2 hx) (sinh_pos_iff.2 (mul_pos hε hx))
  have hc : 1 ≤ cosh x * cosh (ε * x) - sinh x * sinh (ε * x) := by
    rw [← cosh_sub]; exact one_le_cosh _
  nlinarith

lemma unitClockReading_strictMonoOn {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (unitClockReading ε) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact fun x _ => (hasDerivAt_unitClockReading ε x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_unitClockReading ε x).deriv]
    exact div_pos (unitClockReading_deriv_num_pos hε hε1 hx) (pow_pos (cosh_pos _) 2)

lemma clockReading_strictMonoOn {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (clockReading L ε) (Set.Ici 0) := by
  intro w hw w' hw' hww'
  rw [clockReading_eq L ε w, clockReading_eq L ε w']
  have h2L : 0 < 2 * L := by positivity
  refine mul_lt_mul_of_pos_left (unitClockReading_strictMonoOn hε hε1 ?_ ?_ ?_) hL
  · exact div_nonneg hw h2L.le
  · exact div_nonneg hw' h2L.le
  · exact div_lt_div_of_pos_right hww' h2L

/-- Cumulative probability F(u) = ∫₀ᵘ |h(v)|² dv of the clock wavefunction h; v3 eq. (2.14b). -/
def cumulativeProbability (h : ℝ → ℂ) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, ‖h v‖ ^ 2

/-- Phase state Ψₙ(u) = h(u) exp(2πi n F(u)) of the JT clock; v3 eq. (2.14a). -/
def phaseState (h : ℝ → ℂ) (n : ℤ) (u : ℝ) : ℂ :=
  h u * Complex.exp (↑(2 * π * n * cumulativeProbability h u) * Complex.I)

lemma norm_phaseState (h : ℝ → ℂ) (n : ℤ) (u : ℝ) : ‖phaseState h n u‖ = ‖h u‖ := by
  rw [phaseState, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma conj_phaseState_mul (h : ℝ → ℂ) (m n : ℤ) (u : ℝ) :
    (starRingEnd ℂ) (phaseState h m u) * phaseState h n u =
      ↑(‖h u‖ ^ 2) * Complex.exp (↑(2 * π * (n - m) * cumulativeProbability h u) *
        Complex.I) := by
  simp only [phaseState, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_mul_mul_comm, Complex.conj_mul', ← Complex.exp_add]
  push_cast
  ring_nf

lemma hasDerivAt_cumulativeProbability {h : ℝ → ℂ} (hh : Continuous h) (u : ℝ) :
    HasDerivAt (cumulativeProbability h) (‖h u‖ ^ 2) u :=
  intervalIntegral.integral_hasDerivAt_right ((hh.norm.pow 2).intervalIntegrable _ _)
    (hh.norm.pow 2).aestronglyMeasurable.stronglyMeasurableAtFilter (hh.norm.pow 2).continuousAt

lemma integral_phaseState_overlap {h : ℝ → ℂ} (hh : Continuous h) {ℓ : ℝ}
    (hnorm : cumulativeProbability h ℓ = 1) (m n : ℤ) :
    ∫ u in (0 : ℝ)..ℓ, (starRingEnd ℂ) (phaseState h m u) * phaseState h n u =
      if m = n then 1 else 0 := by
  simp_rw [conj_phaseState_mul]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal]
    exact_mod_cast hnorm
  · set k : ℝ := 2 * π * (n - m)
    have hk0 : (k : ℂ) ≠ 0 := by
      have : (n : ℝ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Ne.symm hmn)
      exact Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) this)
    have hk : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero hk0 Complex.I_ne_zero
    have hderiv : ∀ u ∈ Set.uIcc 0 ℓ, HasDerivAt
        (fun u => Complex.exp (↑(k * cumulativeProbability h u) * Complex.I) / (k * Complex.I))
        (↑(‖h u‖ ^ 2) * Complex.exp (↑(k * cumulativeProbability h u) * Complex.I)) u := by
      intro u _
      have hF := (hasDerivAt_cumulativeProbability hh u).ofReal_comp.const_mul (k : ℂ)
      have := ((hF.mul_const Complex.I).cexp).div_const ((k : ℂ) * Complex.I)
      convert this using 1
      · ext; push_cast; ring_nf
      · push_cast; field_simp
    have hcont : Continuous fun u =>
        ↑(‖h u‖ ^ 2) * Complex.exp (↑(k * cumulativeProbability h u) * Complex.I) := by
      have hF : Continuous (cumulativeProbability h) :=
        continuous_iff_continuousAt.2 fun u =>
          (hasDerivAt_cumulativeProbability hh u).continuousAt
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h0 : cumulativeProbability h 0 = 0 := by simp [cumulativeProbability]
    have hexp : Complex.exp (↑k * Complex.I) = 1 := by
      have : (k : ℂ) * Complex.I = ↑(n - m) * (2 * π * Complex.I) := by
        simp only [k]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hnorm, h0, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, hexp,
      sub_self]

lemma not_isTraceClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {W : E →L[ℂ] E} (hW0 : 0 ≤ W) {w : Set E} (b : HilbertBasis w ℂ E)
    {e : ℕ → w} (he : Function.Injective e) {c : ℝ} (hc : 0 < c)
    (hW : ∀ n, (inner ℂ (b (e n)) (W (b (e n)))).re = c) :
    ¬ PhyslibAlpha.ProbabilisticTheory.IsTraceClass W := by
  intro h
  have hs := (Complex.reCLM.summable
    (PhyslibAlpha.ProbabilisticTheory.summable_inner_of_nonneg hW0 h b)).comp_injective he
  simp only [Function.comp_def, Complex.reCLM_apply, hW] at hs
  exact hc.ne' (summable_const_iff c |>.1 hs)

end
end JTGravity
end GeneralRelativity
