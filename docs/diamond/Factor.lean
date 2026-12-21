/-!
# Pure states and type I in the null-cone construction

Lean 4.36, Init only. The analytic inputs are stated in `CyclicData`.
`A` models the positive cone, `R` the real scalars, `C` the complex scalars,
and `H` a Hilbert space. We use real coordinates of complex coefficients
to prove irreducibility without a Radon–Nikodym theorem.
-/

namespace NullCone.PureState

open Std Lean.Grind

structure Cone (A : Type u) (R : Type v) where
  unit : A
  add : A → A → A
  scale : R → A → A

variable {A : Type u} {R : Type v} [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Linearity restricted to positive arguments and nonnegative scalings. -/
def RealLinear (P : Cone A R) (f : A → R) : Prop :=
  (∀ a b, f (P.add a b) = f a + f b) ∧
    ∀ r : R, 0 ≤ r → ∀ a, f (P.scale r a) = r * f a

def State (P : Cone A R) (ω : A → R) : Prop :=
  RealLinear P ω ∧ ω P.unit = 1 ∧ ∀ a, 0 ≤ ω a

/-- Extremality via the midpoint criterion. -/
def Pure (P : Cone A R) (ω : A → R) : Prop :=
  State P ω ∧ ∀ f g, State P f → State P g →
    (∀ a, f a + g a = ω a + ω a) → f = ω

variable {P : Cone A R} {ω f : A → R}

/-- One side of a symmetric perturbation of a state by a centered form. -/
private theorem perturbed_state {M : R} (hω : State P ω) (hf : RealLinear P f)
    (hzero : f P.unit = 0) (hM : 0 < M) (hb : ∀ a, -(M * ω a) ≤ f a) :
    State P (fun a => ω a + M⁻¹ * f a) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    simp only [hω.1.1, hf.1]
    grind -linarith
  · intro r hr a
    simp only [hω.1.2 r hr, hf.2 r hr]
    grind -linarith
  · simp only [hzero, hω.2.1, Semiring.mul_zero, Semiring.add_zero]
  · intro a
    have h := OrderedRing.mul_le_mul_of_nonneg_left (hb a)
      (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hM))
    rw [Ring.mul_neg, ← Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hM),
      Semiring.one_mul] at h
    grind

/-- A real linear form bounded in absolute value by a multiple of a pure
state is proportional to that state. No endpoint cases for its mass. -/
theorem Pure.proportional {K : R} (hω : Pure P ω) (hf : RealLinear P f)
    (hK : 0 < K) (hb : ∀ a, -(K * ω a) ≤ f a ∧ f a ≤ K * ω a) :
    ∀ a, f a = f P.unit * ω a := by
  let g := fun a => f a - f P.unit * ω a
  have hg : RealLinear P g := by
    constructor
    · intro a b
      unfold g
      rw [hf.1, hω.1.1.1]
      grind -linarith
    · intro r hr a
      unfold g
      rw [hf.2 r hr, hω.1.1.2 r hr]
      grind -linarith
  have hg0 : g P.unit = 0 := by
    unfold g
    rw [hω.1.2.1, Semiring.mul_one, AddCommGroup.sub_self]
  have hbound (a : A) :
      -((K + K) * ω a) ≤ g a ∧ -((K + K) * ω a) ≤ -g a := by
    have hu := hb P.unit
    rw [hω.1.2.1, Semiring.mul_one] at hu
    have hlu := OrderedRing.mul_le_mul_of_nonneg_right hu.1 (hω.1.2.2 a)
    have hhu := OrderedRing.mul_le_mul_of_nonneg_right hu.2 (hω.1.2.2 a)
    rw [Ring.neg_mul] at hlu
    rw [show (K + K) * ω a = K * ω a + K * ω a by grind -linarith]
    have ha := hb a
    unfold g
    grind
  have hM : 0 < K + K := by grind
  have hp := perturbed_state hω.1 hg hg0 hM (fun a => (hbound a).1)
  have hneg : RealLinear P (fun a => -g a) := by
    constructor
    · intro a b
      simp only [hg.1]
      grind -linarith
    · intro r hr a
      simp only [hg.2 r hr, Ring.mul_neg]
  have hm := perturbed_state hω.1 hneg (by rw [hg0]; grind -linarith) hM
    (fun a => (hbound a).2)
  have heq := hω.2 _ _ hp hm (fun a => by grind -linarith)
  intro a
  have hga := congrFun heq a
  have hinv := Field.mul_inv_cancel (Preorder.ne_of_gt hM)
  change ω a + (K + K)⁻¹ * (f a - f P.unit * ω a) = ω a at hga
  grind -linarith

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- An extreme extension of a pure restriction is pure. The analytic
existence of an extreme point belongs to the compactness argument. -/
theorem pure_of_extreme_extension {B : Type w} {Q : Cone B R} {φ : B → R}
    (ι : B → A) (hres : ∀ g, State P g → State Q (g ∘ ι))
    (hφ : Pure Q φ) (hω : State P ω) (he : ω ∘ ι = φ)
    (hext : ∀ g h, State P g → State P h → g ∘ ι = φ → h ∘ ι = φ →
      (∀ a, g a + h a = ω a + ω a) → g = ω) : Pure P ω := by
  refine ⟨hω, ?_⟩
  intro g h hg hh hmid
  have hmid' (b : B) : (g ∘ ι) b + (h ∘ ι) b = φ b + φ b := by
    rw [← he]
    exact hmid _
  have hg' := hφ.2 _ _ (hres g hg) (hres h hh) hmid'
  have hh' := hφ.2 _ _ (hres h hh) (hres g hg)
    (fun b => by rw [Semiring.add_comm]; exact hmid' b)
  exact hext g h hg hh hg' hh' hmid

/-- Interfaces used from a cyclic representation on a complex Hilbert
space. `op` denotes bounded complex-linear maps and `coord false/true`
are the real/imaginary coordinates. The two density properties state that
the span of the positive orbit is total. `numericBound` is the usual
numerical-radius estimate for a bounded operator, with any positive bound. -/
structure CyclicData (P : Cone A R) (ω : A → R) (C : Type w) [Field C] (H : Type x) where
  ξ : H
  zero : H
  smul : C → H → H
  conj : C → C
  inner : H → H → C
  cast : R → C
  coord : Bool → C → R
  π : A → H → H
  op : (H → H) → Prop
  unitAct : ∀ x, π P.unit x = x
  positiveRoot : ∀ a, ∃ b, ∀ x, π a x = π b (π b x)
  symmetric : ∀ a x y, inner (π a x) y = inner x (π a y)
  realLinear : ∀ j x, RealLinear P (fun a => coord j (inner (π a ξ) x))
  vacuum : ∀ a, inner (π a ξ) ξ = cast (ω a)
  realCast : ∀ r, coord false (cast r) = r
  castOne : cast 1 = 1
  coordMul : ∀ j z r, coord j (z * cast r) = coord j z * r
  separate : ∀ z w, (∀ j, coord j z = coord j w) → z = w
  total : ∀ x y, (∀ a, inner (π a ξ) x = inner (π a ξ) y) → x = y
  dense : ∀ T U, op T → op U → (∀ a, T (π a ξ) = U (π a ξ)) → T = U
  numericBound : ∀ T, op T → ∃ K : R, 0 < K ∧ ∀ j x,
    -(K * coord false (inner x x)) ≤ coord j (inner x (T x)) ∧
    coord j (inner x (T x)) ≤ K * coord false (inner x x)
  scalarOp : ∀ z, op (smul z)
  rankOp : ∀ v, op (fun x => smul (inner ξ x) v)
  repOp : ∀ a, op (π a)
  mapScalar : ∀ T, op T → ∀ z x, T (smul z x) = smul z (T x)
  oneSmul : ∀ x, smul 1 x = x
  zeroSmul : ∀ x, smul 0 x = zero
  smulZero : ∀ z, smul z zero = zero
  innerRight : ∀ x y z, inner x (smul z y) = z * inner x y
  innerLeft : ∀ x y z, inner (smul z x) y = conj z * inner x y
  hermitian : ∀ x y, conj (inner x y) = inner y x

variable {C : Type w} [Field C] {H : Type x}

namespace CyclicData

variable (G : CyclicData P ω C H)

/-- The positive cone linearly spans the represented algebra. -/
def InCommutant (T : H → H) : Prop :=
  G.op T ∧ ∀ a x, T (G.π a x) = G.π a (T x)

def InBicommutant (T : H → H) : Prop :=
  G.op T ∧ ∀ U, G.InCommutant U → ∀ x, T (U x) = U (T x)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Move the square root of the positive input through a commuting
operator, turning a vector bound into an order bound. -/
theorem coefficient_bound {T : H → H} (hT : G.InCommutant T) :
    ∃ K : R, 0 < K ∧ ∀ j a,
      -(K * ω a) ≤ G.coord j (G.inner (G.π a G.ξ) (T G.ξ)) ∧
      G.coord j (G.inner (G.π a G.ξ) (T G.ξ)) ≤ K * ω a := by
  obtain ⟨K, hK, hb⟩ := G.numericBound T hT.1
  refine ⟨K, hK, ?_⟩
  intro j a
  obtain ⟨b, hs⟩ := G.positiveRoot a
  have hw := G.vacuum a
  rw [hs, G.symmetric b] at hw
  have ht := hb j (G.π b G.ξ)
  rw [hw, G.realCast, hT.2 b] at ht
  rw [hs, G.symmetric b]
  exact ht

/-- Purity forces each operator in the commutant to be scalar. -/
theorem commutant_scalar (hω : Pure P ω) {T : H → H} (hT : G.InCommutant T) :
    T = G.smul (G.inner G.ξ (T G.ξ)) := by
  let c := G.inner G.ξ (T G.ξ)
  obtain ⟨K, hK, hb⟩ := G.coefficient_bound hT
  have hξ : T G.ξ = G.smul c G.ξ := by
    apply G.total
    intro a
    apply G.separate
    intro j
    rw [G.innerRight, G.vacuum, G.coordMul]
    have h := hω.proportional (G.realLinear j (T G.ξ)) hK (hb j) a
    simpa only [G.unitAct] using h
  apply G.dense _ _ hT.1 (G.scalarOp c)
  intro a
  rw [hT.2, hξ, G.mapScalar _ (G.repOp a)]

/-- The generated von Neumann algebra contains every bounded operator. -/
theorem bicommutant_all (hω : Pure P ω) {T : H → H} :
    G.InBicommutant T ↔ G.op T := by
  refine ⟨fun h => h.1, fun hT => ⟨hT, ?_⟩⟩
  intro U hU x
  rw [G.commutant_scalar hω hU, G.mapScalar _ hT]

def Projection (Q : H → H) : Prop :=
  (∀ x, Q (Q x) = Q x) ∧ ∀ x y, G.inner (Q x) y = G.inner x (Q y)

def Minimal (E : H → H) : Prop :=
  G.Projection E ∧ G.InBicommutant E ∧ E ≠ (fun _ => G.zero) ∧
    ∀ Q, G.InBicommutant Q → G.Projection Q → (∀ x, Q (E x) = Q x) →
      Q = (fun _ => G.zero) ∨ Q = E

def IsFactor : Prop :=
  ∀ T, G.InBicommutant T →
    (∀ U, G.InBicommutant U → ∀ x, T (U x) = U (T x)) → ∃ z, T = G.smul z

def IsTypeIFactor : Prop := G.IsFactor ∧ ∃ E, G.Minimal E

def vacuumProjection (x : H) : H := G.smul (G.inner G.ξ x) G.ξ

/-- The center is scalar. -/
theorem factor (hω : Pure P ω) : G.IsFactor := by
  intro T hT hcentral
  have hcomm : G.InCommutant T := by
    exact ⟨hT.1, fun a => hcentral _ ((G.bicommutant_all hω).mpr (G.repOp a))⟩
  exact ⟨_, G.commutant_scalar hω hcomm⟩

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Rank one projections are minimal. One-sided domination `QE = Q`
suffices because both operators are self-adjoint. -/
theorem minimal_of_vacuum (hω : State P ω) (hE : G.InBicommutant G.vacuumProjection) :
    G.Minimal G.vacuumProjection := by
  let E := G.vacuumProjection
  have hnorm : G.inner G.ξ G.ξ = 1 := by
    have h := G.vacuum P.unit
    rw [G.unitAct, hω.2.1, G.castOne] at h
    exact h
  have hfix : E G.ξ = G.ξ := by
    unfold E vacuumProjection
    rw [hnorm, G.oneSmul]
  have hproj : G.Projection E := by
    constructor
    · intro x
      unfold E vacuumProjection
      rw [G.innerRight, hnorm, Semiring.mul_one]
    · intro x y
      unfold E vacuumProjection
      rw [G.innerLeft, G.innerRight, G.hermitian, CommSemiring.mul_comm]
  have hne : E ≠ (fun _ => G.zero) := by
    intro h
    have h0 : G.ξ = G.zero := hfix.symm.trans (congrFun h _)
    have hx := G.innerRight G.ξ G.ξ 0
    rw [G.zeroSmul, ← h0, hnorm, Semiring.zero_mul] at hx
    exact Field.zero_ne_one hx.symm
  refine ⟨hproj, hE, hne, ?_⟩
  intro Q hQ hq hQE
  have hEQ (x : H) : E (Q x) = Q x := by
    apply G.total
    intro a
    rw [← hproj.2, ← hq.2, show Q (E (G.π a G.ξ)) = _ from hQE _, hq.2]
  let z := G.inner G.ξ (Q G.ξ)
  have hz : Q G.ξ = G.smul z G.ξ := (hEQ G.ξ).symm
  have hzz : z * z = z := by
    calc
      z * z = G.inner G.ξ (G.smul z (Q G.ξ)) := (G.innerRight _ _ _).symm
      _ = G.inner G.ξ (Q (G.smul z G.ξ)) := by rw [G.mapScalar _ hQ.1]
      _ = z := by rw [← hz, hq.1]
  have hact (x : H) : Q x = G.smul (G.inner G.ξ x) (Q G.ξ) :=
    (hQE x).symm.trans (G.mapScalar Q hQ.1 _ _)
  by_cases h : z = 0
  · left
    rw [h, G.zeroSmul] at hz
    funext x
    rw [hact x, hz, G.smulZero]
  · right
    have hz1 : z = 1 := by
      have hmul := congrArg (fun w => z⁻¹ * w) hzz
      change z⁻¹ * (z * z) = z⁻¹ * z at hmul
      rwa [← Semiring.mul_assoc, Field.inv_mul_cancel h, Semiring.one_mul] at hmul
    rw [hz1, G.oneSmul] at hz
    funext x
    rw [hact x, hz]
    rfl

/-- The generated algebra is a factor with a minimal projection. -/
theorem typeI_of_pure (hω : Pure P ω) : G.IsTypeIFactor :=
  ⟨G.factor hω, G.vacuumProjection,
    G.minimal_of_vacuum hω.1 ((G.bicommutant_all hω).mpr (G.rankOp G.ξ))⟩

end CyclicData

/-- Incoming vacuum purity by finite-mode localization. For each positive
`a`, put d = a − ω(a)1. Given positive contractions E_n fixing the vacuum,
`miss n` represents 1 − E_n, `variance a` represents d², `localized n a`
represents d E_n d and `part ψ n a` represents Re ψ(E_n d). The two
inequalities are applications of Cauchy–Schwarz. Only an arbitrarily small
vacuum expectation of d E_n d is required. -/
theorem pure_of_localization {N : Type w} (hω : State P ω)
    (miss : N → A) (variance : A → A) (localized : N → A → A)
    (part : (A → R) → N → A → R)
    (hfix : ∀ n, ω (miss n) = 0)
    (hsmall : ∀ a (ε : R), 0 < ε → ∃ n, ω (localized n a) < ε)
    (hCS : ∀ ψ, State P ψ → ∀ n a,
      (part ψ n a) ^ 2 ≤ ψ (localized n a) ∧
      (ψ a - ω a - part ψ n a) ^ 2 ≤ ψ (miss n) * ψ (variance a)) :
    Pure P ω := by
  refine ⟨hω, ?_⟩
  intro ψ χ hψ hχ hmid
  have hdom (x : A) : ψ x ≤ ω x + ω x := by
    rw [← hmid x]
    have hx := hχ.2.2 x
    grind
  have hmiss (n : N) : ψ (miss n) = 0 := by
    have h := hdom (miss n)
    rw [hfix] at h
    have hn := hψ.2.2 (miss n)
    grind
  funext a
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < (ψ a - ω a) ^ 2 := OrderedRing.sq_pos (by grind)
  have htwo : (0 : R) < 2 := by grind
  have hh : 0 < (ψ a - ω a) ^ 2 / 2 := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos hpos (Field.IsOrdered.inv_pos_iff.mpr htwo)
  obtain ⟨n, hn⟩ := hsmall a _ hh
  obtain ⟨hleft, hright⟩ := hCS ψ hψ n a
  rw [hmiss, Semiring.zero_mul] at hright
  have heq : ψ a - ω a = part ψ n a := by
    apply Classical.byContradiction
    intro hx
    exact not_le_of_gt (OrderedRing.sq_pos (a := ψ a - ω a - part ψ n a) (by grind)) hright
  rw [← heq] at hleft
  have hle := le_trans hleft (hdom _)
  have hlt := OrderedAdd.add_lt_add hn hn
  have hhalf (z : R) : z / 2 + z / 2 = z := by
    rw [Field.div_eq_mul_inv]
    have hinv := Field.mul_inv_cancel (Preorder.ne_of_gt htwo)
    grind -linarith
  rw [hhalf] at hlt
  exact not_le_of_gt hlt hle

/-- Compose the two purity steps with the commutant argument. The input
`hext` is extremality among *all* extensions fixing the incoming state.
Extremality after imposing extra gluing equations would not suffice. -/
theorem typeI_of_extreme_extension {B : Type w} {Q : Cone B R} {φ : B → R}
    (G : CyclicData P ω C H) (ι : B → A) (hres : ∀ g, State P g → State Q (g ∘ ι))
    (hφ : Pure Q φ) (hω : State P ω) (he : ω ∘ ι = φ)
    (hext : ∀ g h, State P g → State P h → g ∘ ι = φ → h ∘ ι = φ →
      (∀ a, g a + h a = ω a + ω a) → g = ω) : G.IsTypeIFactor :=
  G.typeI_of_pure (pure_of_extreme_extension ι hres hφ hω he hext)

#print axioms pure_of_localization
#print axioms pure_of_extreme_extension
#print axioms Pure.proportional
#print axioms CyclicData.coefficient_bound
#print axioms CyclicData.commutant_scalar
#print axioms CyclicData.bicommutant_all
#print axioms CyclicData.minimal_of_vacuum
#print axioms CyclicData.typeI_of_pure
#print axioms typeI_of_extreme_extension

end NullCone.PureState
