/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # Isometries with orthogonal ranges from a Hilbert basis -/

@[expose] public section

namespace HilbertBasis
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {ι : Type*} (b : HilbertBasis ι ℂ E)

/-- Closed span of the basis vectors `b (f i)` (helper for `exists_two_isometries`). -/
def rangeSubspace (f : ι → ι) : Submodule ℂ E :=
  (Submodule.span ℂ (b '' (Set.range f)ᶜ))ᗮ

instance (f : ι → ι) : CompleteSpace (rangeSubspace b f) := by
  unfold rangeSubspace
  infer_instance

omit [CompleteSpace E] in

lemma mem_rangeSubspace (f : ι → ι) (i : ι) : b (f i) ∈ rangeSubspace b f := by
  rw [rangeSubspace, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
    rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx => by
    rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨j, hj, rfl⟩
  have hji : j ≠ f i := fun h => hj ⟨i, h.symm⟩
  exact b.orthonormal.2 hji

/-- The vectors `b (f i)` as a Hilbert basis of `rangeSubspace b f` (helper; no paper equation). -/
def rangeBasis (f : ι → ι) (hf : Function.Injective f) :
    HilbertBasis ι ℂ (rangeSubspace b f) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i => ⟨b (f i), mem_rangeSubspace b f i⟩)
    (by
      refine ⟨fun i => by simp [b.orthonormal.1], fun i j hij => ?_⟩
      simpa [Submodule.coe_inner] using b.orthonormal.2 (hf.ne hij))
    (by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hzK := z.2
      have hb : ∀ j, inner ℂ (b j) (z : E) = 0 := by
        intro j
        by_cases hj : j ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hj
          have := Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range_self i)) hz
          simpa [Submodule.coe_inner] using this
        · exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_image_of_mem b hj)) hzK
      have : b.repr (z : E) = 0 := by
        ext j
        rw [b.repr_apply_apply, hb j]
        rfl
      ext
      simpa using this)

/-- Isometry of `E` sending `b i` to `b (f i)`, for injective `f` (helper; no paper equation). -/
def rangeIsometry (f : ι → ι) (hf : Function.Injective f) : E →L[ℂ] E :=
  ((rangeSubspace b f).subtypeₗᵢ.comp
    (b.repr.trans (rangeBasis b f hf).repr.symm).toLinearIsometry).toContinuousLinearMap

lemma rangeIsometry_mem (f : ι → ι) (hf : Function.Injective f) (x : E) :
    rangeIsometry b f hf x ∈ rangeSubspace b f :=
  Subtype.prop _

lemma inner_rangeIsometry (f : ι → ι) (hf : Function.Injective f) (x y : E) :
    inner ℂ (rangeIsometry b f hf x) (rangeIsometry b f hf y) = inner ℂ x y :=
  LinearIsometry.inner_map_map _ x y

omit [CompleteSpace E] in

lemma inner_eq_zero_of_disjoint {f g : ι → ι} (hfg : Disjoint (Set.range f) (Set.range g))
    {x y : E} (hx : x ∈ rangeSubspace b f) (hy : y ∈ rangeSubspace b g) :
    inner ℂ x y = 0 := by
  rw [← b.tsum_inner_mul_inner x y]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  by_cases hj : j ∈ Set.range f
  · have hj' : j ∉ Set.range g := Set.disjoint_left.mp hfg hj
    rw [Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_image_of_mem b hj')) hy, mul_zero]
  · rw [← inner_conj_symm, Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_image_of_mem b hj)) hx, map_zero, zero_mul]

lemma star_rangeIsometry_mul_self (f : ι → ι) (hf : Function.Injective f) :
    star (rangeIsometry b f hf) * rangeIsometry b f hf = 1 := by
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_rangeIsometry,
    one_apply_eq_self]

lemma star_rangeIsometry_mul_eq_zero {f g : ι → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : Disjoint (Set.range f) (Set.range g)) :
    star (rangeIsometry b f hf) * rangeIsometry b g hg = 0 := by
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_right]
  exact inner_eq_zero_of_disjoint b hfg (rangeIsometry_mem b f hf y)
    (rangeIsometry_mem b g hg x)

include b in

lemma exists_two_isometries [Infinite ι] :
    ∃ S₁ S₂ : E →L[ℂ] E, star S₁ * S₁ = 1 ∧ star S₂ * S₂ = 1 ∧ star S₁ * S₂ = 0 := by
  have hc : Cardinal.mk (ι ⊕ ι) = Cardinal.mk ι := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk ι)]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  have hf : Function.Injective (e ∘ Sum.inl) := e.injective.comp Sum.inl_injective
  have hg : Function.Injective (e ∘ Sum.inr) := e.injective.comp Sum.inr_injective
  have hfg : Disjoint (Set.range (e ∘ Sum.inl)) (Set.range (e ∘ Sum.inr)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    simp at hj
  exact ⟨_, _, star_rangeIsometry_mul_self b _ hf, star_rangeIsometry_mul_self b _ hg,
    star_rangeIsometry_mul_eq_zero b hf hg hfg⟩

include b in
omit [CompleteSpace E] in

lemma finiteDimensional_of_finite [Finite ι] : FiniteDimensional ℂ E :=
  have := Fintype.ofFinite ι
  Module.Finite.of_basis b.toOrthonormalBasis.toBasis

end
end HilbertBasis
