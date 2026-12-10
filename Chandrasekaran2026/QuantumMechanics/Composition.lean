/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Chandrasekaran2026.ForMathlib.HilbertBasis.Sums

/-! # Composing transition amplitudes through projected cuts -/

@[expose] public section

namespace QuantumMechanics
noncomputable section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The state U_{j-1} ⋯ U_0 ψ after j steps, keeping all intermediate states; v3 eq. (4.54). -/
def fullEvolution (U : ℕ → E →L[ℂ] E) (ψ : E) : ℕ → E
  | 0 => ψ
  | j + 1 => U j (fullEvolution U ψ j)

/-- The state U_{j-1} P_{j-1} ⋯ U_0 P_0 ψ, keeping only the range of each P_i; v3 eq. (4.54). -/
def projectedEvolution (U P : ℕ → E →L[ℂ] E) (ψ : E) : ℕ → E
  | 0 => ψ
  | j + 1 => U j (P j (projectedEvolution U P ψ j))

lemma norm_fullEvolution_sub_projectedEvolution_le {U P : ℕ → E →L[ℂ] E}
    (hU : ∀ j x, ‖U j x‖ ≤ ‖x‖) (hP : ∀ j x, ‖P j x‖ ≤ ‖x‖) (ψ : E) (m : ℕ) :
    ‖fullEvolution U ψ m - projectedEvolution U P ψ m‖ ≤
      ∑ j ∈ Finset.range m, ‖fullEvolution U ψ j - P j (fullEvolution U ψ j)‖ := by
  induction m with
  | zero => simp [fullEvolution, projectedEvolution]
  | succ m ih =>
    set X := fullEvolution U ψ m
    set Y := projectedEvolution U P ψ m
    have hsplit : fullEvolution U ψ (m + 1) - projectedEvolution U P ψ (m + 1) =
        U m ((X - P m X) + P m (X - Y)) := by
      simp only [fullEvolution, projectedEvolution, X, Y, map_sub, map_add]
      abel
    rw [hsplit, Finset.sum_range_succ]
    calc ‖U m ((X - P m X) + P m (X - Y))‖ ≤ ‖(X - P m X) + P m (X - Y)‖ := hU m _
      _ ≤ ‖X - P m X‖ + ‖X - Y‖ := (norm_add_le _ _).trans (by gcongr; exact hP m _)
      _ ≤ _ := by linarith

lemma norm_inner_projected_evolution_sub_le [CompleteSpace E] {U P : ℕ → E →L[ℂ] E}
    (hU : ∀ j, U j ∈ unitary (E →L[ℂ] E)) (hP : ∀ j, IsStarProjection (P j))
    (φ ψ : E) (m : ℕ) :
    ‖inner ℂ φ (fullEvolution U ψ m - projectedEvolution U P ψ m)‖ ≤
      ‖φ‖ * ∑ j ∈ Finset.range m, ‖fullEvolution U ψ j - P j (fullEvolution U ψ j)‖ := by
  have hU' : ∀ j x, ‖U j x‖ ≤ ‖x‖ := fun j x =>
    (ContinuousLinearMap.norm_map_of_mem_unitary (hU j) x).le
  have hP' : ∀ j x, ‖P j x‖ ≤ ‖x‖ := fun j x => by
    simpa using (P j).le_of_opNorm_le ((hP j).norm_le) x
  exact (norm_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
    (norm_fullEvolution_sub_projectedEvolution_le hU' hP' ψ m) (norm_nonneg φ)

lemma tendsto_projected_evolution_inner [CompleteSpace E] {U : ℕ → E →L[ℂ] E}
    {P : ℕ → ℕ → E →L[ℂ] E} (hU : ∀ j, U j ∈ unitary (E →L[ℂ] E))
    (hP : ∀ n j, IsStarProjection (P n j))
    (hconv : ∀ j x, Tendsto (fun n => P n j x) atTop (𝓝 x)) (φ ψ : E) (m : ℕ) :
    Tendsto (fun n => inner ℂ φ (projectedEvolution U (P n) ψ m)) atTop
      (𝓝 (inner ℂ φ (fullEvolution U ψ m))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => ‖φ‖ * ∑ j ∈ Finset.range m,
      ‖fullEvolution U ψ j - P n j (fullEvolution U ψ j)‖) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∑ j ∈ Finset.range m,
        ‖fullEvolution U ψ j - P n j (fullEvolution U ψ j)‖) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range m) fun j _ =>
        ((hconv j (fullEvolution U ψ j)).const_sub (fullEvolution U ψ j)).norm
      simpa using this
    simpa using h.const_mul ‖φ‖
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_sub_rev, ← inner_sub_right]
  exact norm_inner_projected_evolution_sub_le hU (hP n) φ ψ m

end
end QuantumMechanics
