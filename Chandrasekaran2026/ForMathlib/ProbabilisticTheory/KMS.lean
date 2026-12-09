/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Chandrasekaran2026.ForMathlib.HilbertBasis.Isometries
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.OrthonormalMeasurement
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Trace
public import PhyslibAlpha.ProbabilisticTheory.State.Basic

/-! # The finite-dimensionality criterion for bounded boost weights -/

@[expose] public section

namespace PhyslibAlpha.ProbabilisticTheory
namespace KMS
noncomputable section

open ComplexOrder InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Functional X ↦ φ(W^{-1/2} X W^{-1/2}) of a state φ; W plays ρ̃_D of v3 eqs. (5.35b), (5.44). -/
def kmsTrace (φ : 𝓢[ℂ, E →L[ℂ] E]) (W : E →L[ℂ] E) : 𝓟[ℂ, E →L[ℂ] E] :=
  φ.toPositiveLinearMap.comp (PositiveLinearMap.conjugateₚ ℂ (CFC.sqrt (Ring.inverse W)))

lemma kmsTrace_apply (φ : 𝓢[ℂ, E →L[ℂ] E]) (W X : E →L[ℂ] E) :
    kmsTrace φ W X = φ (CFC.sqrt (Ring.inverse W) * X * CFC.sqrt (Ring.inverse W)) := by
  simp only [kmsTrace, PositiveLinearMap.comp_apply, PositiveLinearMap.coe_toLinearMap,
    PositiveLinearMap.conjugateₚ_apply, (CFC.sqrt_nonneg (Ring.inverse W)).isSelfAdjoint.star_eq]
  rfl

lemma sqrt_inverse_mul_self {W : E →L[ℂ] E} (hW : IsUnit W) (hW0 : 0 ≤ W) :
    CFC.sqrt (Ring.inverse W) * CFC.sqrt (Ring.inverse W) = Ring.inverse W := by
  refine CFC.sqrt_mul_sqrt_self _ ?_
  obtain ⟨u, rfl⟩ := hW
  rw [Ring.inverse_unit]
  exact CFC.inv_nonneg_of_nonneg u hW0

lemma commute_sqrt_inverse {W : E →L[ℂ] E} (hW : IsUnit W) :
    Commute (CFC.sqrt (Ring.inverse W)) W := by
  have hc : Commute (Ring.inverse W) W :=
    (Ring.inverse_mul_cancel W hW).trans (Ring.mul_inverse_cancel W hW).symm
  rw [CFC.sqrt_eq_cfc]
  exact hc.cfc_nnreal _

lemma sqrt_inverse_mul_mul_sqrt_inverse {W : E →L[ℂ] E} (hW : IsUnit W) (hW0 : 0 ≤ W) :
    CFC.sqrt (Ring.inverse W) * W * CFC.sqrt (Ring.inverse W) = 1 := by
  rw [(commute_sqrt_inverse hW).eq, mul_assoc, sqrt_inverse_mul_self hW hW0,
    Ring.mul_inverse_cancel W hW]

lemma kmsTrace_eq_mul_inverse {φ : 𝓢[ℂ, E →L[ℂ] E]} {W : E →L[ℂ] E} (hW : IsUnit W)
    (hW0 : 0 ≤ W) (hkms : ∀ X Y, φ (X * Y) = φ (Y * (W * X * Ring.inverse W)))
    (X : E →L[ℂ] E) : kmsTrace φ W X = φ (X * Ring.inverse W) := by
  have hc : W * CFC.sqrt (Ring.inverse W) * Ring.inverse W = CFC.sqrt (Ring.inverse W) := by
    rw [← (commute_sqrt_inverse hW).eq, mul_assoc, Ring.mul_inverse_cancel W hW, mul_one]
  rw [kmsTrace_apply, mul_assoc, hkms, hc, mul_assoc, sqrt_inverse_mul_self hW hW0]

lemma isTracial_kmsTrace {φ : 𝓢[ℂ, E →L[ℂ] E]} {W : E →L[ℂ] E} (hW : IsUnit W)
    (hW0 : 0 ≤ W) (hkms : ∀ X Y, φ (X * Y) = φ (Y * (W * X * Ring.inverse W))) :
    LinearMap.IsTracial (kmsTrace φ W).toLinearMap := fun X Y => by
  rw [PositiveLinearMap.coe_toLinearMap, kmsTrace_eq_mul_inverse hW hW0 hkms,
    kmsTrace_eq_mul_inverse hW hW0 hkms, mul_assoc X, hkms]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc (Ring.inverse W) W, Ring.inverse_mul_cancel W hW, one_mul]

lemma one_le_kmsTrace_one (φ : 𝓢[ℂ, E →L[ℂ] E]) {W : E →L[ℂ] E} (hW : IsUnit W) (hW0 : 0 ≤ W)
    (hW1 : W ≤ 1) : 1 ≤ kmsTrace φ W 1 := by
  have hle := (CFC.sqrt_nonneg (Ring.inverse W)).isSelfAdjoint.conjugate_le_conjugate hW1
  rw [sqrt_inverse_mul_mul_sqrt_inverse hW hW0] at hle
  rw [kmsTrace_apply, ← map_one φ]
  exact OrderHomClass.mono φ hle

lemma sum_le_of_orthogonal_projections (ψ : 𝓟[ℂ, E →L[ℂ] E]) {ι : Type*} (s : Finset ι)
    (P : ι → E →L[ℂ] E) (hselfAdj : ∀ i ∈ s, star (P i) = P i)
    (hidem : ∀ i ∈ s, P i * P i = P i) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    ∑ i ∈ s, ψ (P i) ≤ ψ 1 := by
  classical
  set Q : E →L[ℂ] E := ∑ i ∈ s, P i with hQdef
  have hQQ : Q * Q = Q := by
    rw [hQdef, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => horth i hi j hj (Ne.symm hji)),
      hidem i hi]
  have hQs : star Q = Q := by
    rw [hQdef, star_sum]
    exact Finset.sum_congr rfl hselfAdj
  have hR : star (1 - Q) * (1 - Q) = 1 - Q := by
    rw [star_sub, star_one, hQs, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hQQ]
    abel
  have h := OrderHomClass.mono ψ (sub_nonneg.mp (hR ▸ star_mul_self_nonneg (1 - Q)))
  rwa [hQdef, map_sum] at h

omit [CompleteSpace E] in

lemma card_mul_le_of_rankOne (ψ : 𝓟[ℂ, E →L[ℂ] E]) {ι : Type*} (s : Finset ι) {e : ι → E}
    (he : Orthonormal ℂ e) {p : ℂ} (hp : ∀ i ∈ s, ψ (rankOne ℂ (e i) (e i)) = p) :
    (s.card : ℂ) * p ≤ ψ 1 := by
  have hpos := isPositive_one_sub_sum_rankOne (he.comp _ Subtype.val_injective :
    Orthonormal ℂ (fun i : s => e i))
  have h := OrderHomClass.mono ψ
    (sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos))
  simp only [map_sum, Function.comp_apply] at h
  rwa [Finset.sum_coe_sort s (fun i => ψ (rankOne ℂ (e i) (e i))),
    Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul] at h

lemma not_kms_of_two_isometries {φ : 𝓢[ℂ, E →L[ℂ] E]} {W : E →L[ℂ] E} (hW : IsUnit W)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hkms : ∀ X Y, φ (X * Y) = φ (Y * (W * X * Ring.inverse W)))
    (S₁ S₂ : E →L[ℂ] E) (h₁ : star S₁ * S₁ = 1) (h₂ : star S₂ * S₂ = 1)
    (h₁₂ : star S₁ * S₂ = 0) : False := by
  set ψ := kmsTrace φ W
  have h₂₁ : star S₂ * S₁ = 0 := by simpa using congrArg star h₁₂
  have hψP : ∀ T : E →L[ℂ] E, star T * T = 1 → ψ (T * star T) = ψ 1 := fun T hT => by
    have h := isTracial_kmsTrace hW hW0 hkms T (star T)
    rw [hT] at h
    exact h
  have hidem : ∀ T : E →L[ℂ] E, star T * T = 1 → T * star T * (T * star T) = T * star T :=
    fun T hT => by rw [mul_assoc, ← mul_assoc (star T), hT, one_mul]
  have horth : ∀ T U : E →L[ℂ] E, star T * U = 0 → T * star T * (U * star U) = 0 :=
    fun T U hTU => by rw [mul_assoc, ← mul_assoc (star T), hTU, zero_mul, mul_zero]
  have h := sum_le_of_orthogonal_projections ψ
    (Finset.univ : Finset Bool) (fun b => if b then S₁ * star S₁ else S₂ * star S₂)
    (by intro b _; cases b <;> simp)
    (by intro b _; cases b <;> simp [hidem _ h₁, hidem _ h₂])
    (by
      intro b _ c _ hbc
      cases b <;> cases c <;> simp at hbc ⊢ <;> simp [horth _ _ h₁₂, horth _ _ h₂₁])
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, ite_true, Finset.sum_singleton, Bool.false_eq_true, ite_false] at h
  rw [hψP S₁ h₁, hψP S₂ h₂] at h
  have h1 := one_le_kmsTrace_one φ hW hW0 hW1
  have : ψ 1 ≤ 0 := by linear_combination h
  exact absurd (h1.trans this) (by norm_num)

lemma finiteDimensional_of_kms {φ : 𝓢[ℂ, E →L[ℂ] E]} {W : E →L[ℂ] E} (hW : IsUnit W)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hkms : ∀ X Y, φ (X * Y) = φ (Y * (W * X * Ring.inverse W))) :
    FiniteDimensional ℂ E := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  by_cases hw : Finite w
  · exact b.finiteDimensional_of_finite
  · have : Infinite w := not_finite_iff_infinite.mp hw
    obtain ⟨S₁, S₂, h₁, h₂, h₁₂⟩ := b.exists_two_isometries
    exact (not_kms_of_two_isometries hW hW0 hW1 hkms S₁ S₂ h₁ h₂ h₁₂).elim

end
end KMS
end PhyslibAlpha.ProbabilisticTheory
