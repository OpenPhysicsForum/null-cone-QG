/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Normalized sewing in an area eigenbasis -/

@[expose] public section

namespace GeneralRelativity
namespace CausalDiamond
namespace Sewing
noncomputable section

open Filter Topology

variable {ι : Type*}

/-- Weighted area variance ∑ tᵢ(λᵢ - s₀)² / ∑ tᵢ, i.e. Tr[ρ_P(ŝ - s₀)²]; v3 eqs. (5.37), (D.24). -/
def areaVar (lam t : ι → ℝ) (F : Finset ι) (s₀ : ℝ) : ℝ :=
  (∑ i ∈ F, t i * (lam i - s₀) ^ 2) / ∑ i ∈ F, t i

lemma areaVar_nonneg {lam t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (F : Finset ι) (s₀ : ℝ) :
    0 ≤ areaVar lam t F s₀ :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => ht i)

@[simp]
lemma areaVar_empty (lam t : ι → ℝ) (s₀ : ℝ) : areaVar lam t ∅ s₀ = 0 := by
  simp [areaVar]

lemma exists_accumulation [Infinite ι] {lam : ι → ℝ} {S : ℝ}
    (hlam : ∀ i, lam i ∈ Set.Icc 0 S) :
    ∃ s₀ ∈ Set.Icc 0 S, ∀ ε > 0, {i | |lam i - s₀| < ε}.Infinite := by
  have hle : map lam cofinite ≤ 𝓟 (Set.Icc 0 S) :=
    tendsto_principal.2 (Eventually.of_forall hlam)
  obtain ⟨s₀, hs₀, hcl⟩ := isCompact_Icc.exists_clusterPt hle
  refine ⟨s₀, hs₀, fun ε hε => ?_⟩
  have hev : ∀ᶠ y in 𝓝 s₀, |y - s₀| < ε := by
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with y hy
    rwa [Metric.mem_ball, Real.dist_eq] at hy
  exact frequently_cofinite_iff_infinite.1 (frequently_map.1 (hcl.frequently hev))

lemma areaVar_le_of_biased [DecidableEq ι] {lam t : ι → ℝ} {S c s₀ ε : ℝ} (hc : 0 < c)
    (hlam : ∀ i, lam i ∈ Set.Icc 0 S) (ht : ∀ i, t i ∈ Set.Icc c 1) (hs₀ : s₀ ∈ Set.Icc 0 S)
    {R M : Finset ι} (hRM : Disjoint R M) (hM : ∀ i ∈ M, |lam i - s₀| < ε) :
    areaVar lam t (R ∪ M) s₀ ≤
      (R.card * S ^ 2 + M.card * ε ^ 2) / (c * (R.card + M.card)) := by
  have hR : ∑ i ∈ R, t i * (lam i - s₀) ^ 2 ≤ R.card * S ^ 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    obtain ⟨h0, h1⟩ := hlam i
    obtain ⟨hc0, hc1⟩ := ht i
    obtain ⟨hs0, hs1⟩ := hs₀
    have hsq : (lam i - s₀) ^ 2 ≤ S ^ 2 := by nlinarith
    nlinarith [sq_nonneg (lam i - s₀)]
  have hMb : ∑ i ∈ M, t i * (lam i - s₀) ^ 2 ≤ M.card * ε ^ 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hc0, hc1⟩ := ht i
    have habs := hM i hi
    have hsq : (lam i - s₀) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (lam i - s₀)]
    nlinarith [sq_nonneg (lam i - s₀)]
  have hW : c * (R.card + M.card) ≤ ∑ i ∈ R ∪ M, t i := by
    rw [Finset.sum_union hRM, mul_add, mul_comm c, mul_comm c, ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact add_le_add (Finset.card_nsmul_le_sum _ _ _ fun i _ => (ht i).1)
      (Finset.card_nsmul_le_sum _ _ _ fun i _ => (ht i).1)
  have hnum : 0 ≤ ∑ i ∈ R ∪ M, t i * (lam i - s₀) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc.le.trans (ht i).1) (sq_nonneg _)
  rcases (Nat.eq_zero_or_pos (R.card + M.card)) with h | h
  · have hR0 : R = ∅ := Finset.card_eq_zero.1 (by omega)
    have hM0 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    simp [hR0, hM0]
  · have hpos : 0 < c * (R.card + M.card) := by
      have : (0 : ℝ) < R.card + M.card := by exact_mod_cast h
      positivity
    unfold areaVar
    rw [Finset.sum_union hRM] at hnum ⊢
    exact div_le_div₀ (by positivity) (add_le_add hR hMb) hpos hW

lemma areaVar_le_of_card_le [DecidableEq ι] {lam t : ι → ℝ} {S c s₀ ε k : ℝ} (hc : 0 < c)
    (hk : 0 < k) (hlam : ∀ i, lam i ∈ Set.Icc 0 S) (ht : ∀ i, t i ∈ Set.Icc c 1)
    (hs₀ : s₀ ∈ Set.Icc 0 S) {R M : Finset ι} (hRM : Disjoint R M)
    (hM : ∀ i ∈ M, |lam i - s₀| < ε) (hcard : k ^ 2 * R.card ≤ M.card) :
    areaVar lam t (R ∪ M) s₀ ≤ (S ^ 2 / k ^ 2 + ε ^ 2) / c := by
  refine (areaVar_le_of_biased hc hlam ht hs₀ hRM hM).trans ?_
  have hr : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
  have hb : 0 ≤ S ^ 2 / k ^ 2 + ε ^ 2 := by positivity
  rcases (add_nonneg hr hm).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero]
    exact div_nonneg hb hc.le
  · have hsum : 0 < c * (R.card + M.card) := by positivity
    rw [div_le_div_iff₀ hsum hc]
    have h1 : R.card * S ^ 2 ≤ (R.card + M.card) * (S ^ 2 / k ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg S]
    have h2 : M.card * ε ^ 2 ≤ (R.card + M.card) * ε ^ 2 := by nlinarith [sq_nonneg ε]
    nlinarith

lemma exists_biased_exhaustion_of_accumulation {lam t : ι → ℝ} {S c s₀ : ℝ} (hc : 0 < c)
    (hlam : ∀ i, lam i ∈ Set.Icc 0 S) (ht : ∀ i, t i ∈ Set.Icc c 1) (hs₀ : s₀ ∈ Set.Icc 0 S)
    (hacc : ∀ ε > 0, {i | |lam i - s₀| < ε}.Infinite) {e : ℕ → ι}
    (he : Function.Surjective e) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ (∀ i, ∃ n, i ∈ F n) ∧
      Tendsto (fun n => areaVar lam t (F n) s₀) atTop (𝓝 0) := by
  classical
  have step : ∀ (n : ℕ) (P : Finset ι), ∃ M : Finset ι, Disjoint (insert (e n) P) M ∧
      (∀ i ∈ M, |lam i - s₀| < 1 / (n + 1)) ∧
      M.card = (n + 1) ^ 2 * (insert (e n) P).card := by
    intro n P
    have hA := (hacc (1 / (n + 1)) (by positivity)).sdiff (insert (e n) P).finite_toSet
    obtain ⟨M, hMsub, hMcard⟩ := hA.exists_subset_card_eq ((n + 1) ^ 2 * (insert (e n) P).card)
    refine ⟨M, Finset.disjoint_left.2 fun i hi hiM => (hMsub hiM).2 hi,
      fun i hi => (hMsub hi).1, hMcard⟩
  choose M hMdisj hMclose hMcard using step
  let F : ℕ → Finset ι := fun n => Nat.rec ∅ (fun n P => insert (e n) P ∪ M n P) n
  have hF : ∀ n, F (n + 1) = insert (e n) (F n) ∪ M n (F n) := fun n => rfl
  set C := (S ^ 2 + 1) / c with hC
  have hbound : ∀ n : ℕ, areaVar lam t (F n) s₀ ≤ C / n := by
    intro n
    cases n with
    | zero => simp [F]
    | succ n =>
      rw [hF]
      have hk : (0 : ℝ) < n + 1 := by positivity
      have hcard : ((n : ℝ) + 1) ^ 2 * (insert (e n) (F n)).card ≤ (M n (F n)).card := by
        rw [hMcard]; push_cast; rfl
      refine (areaVar_le_of_card_le hc hk hlam ht hs₀ (hMdisj n (F n)) (hMclose n (F n))
        hcard).trans ?_
      rw [hC, div_div, Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hS : 0 ≤ S ^ 2 := sq_nonneg S
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hS zero_le_one)]
  refine ⟨F, monotone_nat_of_le_succ fun n => ?_, fun i => ?_, ?_⟩
  · rw [hF]
    exact (Finset.subset_insert _ _).trans Finset.subset_union_left
  · obtain ⟨n, rfl⟩ := he i
    exact ⟨n + 1, by rw [hF]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  · exact squeeze_zero (fun n => areaVar_nonneg (fun i => hc.le.trans (ht i).1) _ _) hbound
      (tendsto_const_div_atTop_nhds_zero_nat C)

lemma exists_biased_exhaustion [Countable ι] [Infinite ι] {lam t : ι → ℝ} {S c : ℝ}
    (hc : 0 < c) (hlam : ∀ i, lam i ∈ Set.Icc 0 S) (ht : ∀ i, t i ∈ Set.Icc c 1) :
    ∃ s₀ ∈ Set.Icc 0 S, ∃ F : ℕ → Finset ι, Monotone F ∧ (∀ i, ∃ n, i ∈ F n) ∧
      Tendsto (fun n => areaVar lam t (F n) s₀) atTop (𝓝 0) := by
  obtain ⟨s₀, hs₀, hacc⟩ := exists_accumulation hlam
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  exact ⟨s₀, hs₀, exists_biased_exhaustion_of_accumulation hc hlam ht hs₀ hacc he⟩

lemma exists_exhaustion_tendsto_zero [Countable ι] [Infinite ι] {lam t : ι → ℝ} {S c K : ℝ}
    (hc : 0 < c) (hlam : ∀ i, lam i ∈ Set.Icc 0 S) (ht : ∀ i, t i ∈ Set.Icc c 1)
    {D : Finset ι → ℝ} (hD : ∀ F s₀, |D F| ≤ K * √(areaVar lam t F s₀)) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ (∀ i, ∃ n, i ∈ F n) ∧
      Tendsto (fun n => D (F n)) atTop (𝓝 0) := by
  obtain ⟨s₀, -, F, hmono, hex, hvar⟩ := exists_biased_exhaustion hc hlam ht
  refine ⟨F, hmono, hex, squeeze_zero_norm (fun n => (hD (F n) s₀).trans_eq' rfl) ?_⟩
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hvar
  rw [Real.sqrt_zero] at hsqrt
  simpa using hsqrt.const_mul K

lemma finite_of_sewing [Countable ι] {lam t : ι → ℝ} {S c K Duncut : ℝ} (hc : 0 < c)
    (hlam : ∀ i, lam i ∈ Set.Icc 0 S) (ht : ∀ i, t i ∈ Set.Icc c 1)
    {D : Finset ι → ℝ} (hD : ∀ F s₀, |D F| ≤ K * √(areaVar lam t F s₀))
    (hsew : ∀ F : ℕ → Finset ι, Monotone F → (∀ i, ∃ n, i ∈ F n) →
      Tendsto (fun n => D (F n)) atTop (𝓝 Duncut))
    (hne : Duncut ≠ 0) : Finite ι := by
  by_contra hfin
  have : Infinite ι := not_finite_iff_infinite.1 hfin
  obtain ⟨F, hmono, hex, h0⟩ := exists_exhaustion_tendsto_zero hc hlam ht hD
  exact hne (tendsto_nhds_unique (hsew F hmono hex) h0)

/-- Two area eigenvalues `a` and `b` on index set `ℕ × Bool` (toy example; no paper equation). -/
def twoAreaLam (a b : ℝ) : ℕ × Bool → ℝ := fun x => if x.2 then b else a

/-- Cutoff keeping `Na` states of area `a` and `Nb` of area `b` (toy example; no paper equation). -/
def twoAreaCutoff (Na Nb : ℕ) : Finset (ℕ × Bool) :=
  Finset.range Na ×ˢ {false} ∪ Finset.range Nb ×ˢ {true}

lemma exists_mem_twoAreaCutoff_biased (x : ℕ × Bool) :
    ∃ N₀, ∀ N ≥ N₀, x ∈ twoAreaCutoff (N ^ 2) N := by
  refine ⟨x.1 + 1, fun N hN => ?_⟩
  obtain ⟨n, b⟩ := x
  have hN2 : N ≤ N ^ 2 := by nlinarith
  cases b <;> simp [twoAreaCutoff] <;> omega

/-- Response 2 N_b √(t_a t_b) κ / (N_a t_a + N_b t_b) of the two-area toy example (no paper eq.). -/
def twoAreaResponse (ta tb κ : ℝ) (Na Nb : ℕ) : ℝ :=
  2 * Nb * √(ta * tb) * κ / (Na * ta + Nb * tb)

lemma twoAreaResponse_balanced {ta tb : ℝ} (hta : 0 < ta) (htb : 0 < tb) (κ : ℝ) {N : ℕ}
    (hN : N ≠ 0) :
    twoAreaResponse ta tb κ N N = 2 * √(ta * tb) * κ / (ta + tb) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hsum : ta + tb ≠ 0 := (add_pos hta htb).ne'
  unfold twoAreaResponse
  rw [← mul_add, div_eq_div_iff (mul_ne_zero hN' hsum) hsum]
  ring

lemma tendsto_twoAreaResponse_biased {ta tb : ℝ} (hta : 0 < ta) (htb : 0 ≤ tb) (κ : ℝ) :
    Tendsto (fun N : ℕ => twoAreaResponse ta tb κ (N ^ 2) N) atTop (𝓝 0) := by
  have hden : Tendsto (fun N : ℕ => (N : ℝ) * ta + tb) atTop atTop :=
    tendsto_atTop_add_const_right _ tb
      (tendsto_natCast_atTop_atTop.atTop_mul_const hta)
  have hlim := hden.inv_tendsto_atTop.const_mul (2 * √(ta * tb) * κ)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) * ta + tb := by positivity
  simp only [twoAreaResponse, Pi.inv_apply]
  push_cast
  rw [eq_div_iff (by positivity)]
  field_simp

end
end Sewing
end CausalDiamond
end GeneralRelativity
