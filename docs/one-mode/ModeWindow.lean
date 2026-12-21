/-!
# An exact clock-window count in a single spectral channel

Lean 4.36.0 with Init only. The model starts in mode coordinates. Mode i ≥ 0
has excess clock cost δ (i+1)². All cutoffs include equality. No hypothesis
about a commutator, the dimension, or a trace enters the count.

All coefficient streams are allowed. The same rank proof applies on square
summable streams: the upper bound uses only unit vectors, and the lower
bound tests only unit vectors, even allowing unrestricted generators.
-/
namespace NullCone.ModeWindow
open Std Lean.Grind
variable {K : Type u} [Field K]

/-- The first d entries are the coefficients of a linear combination. -/
def dot (a b : Nat → K) : Nat → K
  | 0 => 0
  | d+1 => dot a b d + a d * b d

def unitVec (K : Type u) [Field K] (j i : Nat) : K := if j = i then 1 else 0

/-- The columns G · j, 0 ≤ j < d, span the range. -/
def RankLE (P : (Nat → K) → (Nat → K)) (d : Nat) : Prop :=
  ∃ G : Nat → Nat → K, ∀ x, ∃ a : Nat → K, ∀ m, dot a (G m) d = P x m

def RankEq (P : (Nat → K) → (Nat → K)) (d : Nat) : Prop :=
  RankLE P d ∧ ∀ b, b < d → ¬RankLE P b

theorem dot_sub (a b v : Nat → K) (r : K) (d : Nat) :
    dot (fun j => a j - r * b j) v d = dot a v d - r * dot b v d := by
  induction d with
  | zero => simp only [dot]; grind
  | succ d ih => simp only [dot, ih]; grind

theorem dot_unit (a : Nat → K) (i d : Nat) :
    dot a (unitVec K i) d = if i < d then a i else 0 := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    rw [dot, ih]
    by_cases e : i = d
    · subst d; simp [unitVec, Semiring.mul_one]; grind
    · have h : i < d + 1 ↔ i < d := by omega
      simp [unitVec, e, h, Semiring.mul_zero, Semiring.add_zero]

/-- Gaussian elimination: d columns cannot generate the d+1 coordinate
axes. Remove one axis with a nonzero last coefficient and use it to cancel
that coefficient on every other axis. -/
theorem too_few (d : Nat) (a v : Nat → Nat → K)
    (h : ∀ i, i ≤ d → ∀ j, j ≤ d → dot (a i) (v j) d = unitVec K i j) : False := by
  induction d generalizing a v with
  | zero =>
    have z := h 0 (by omega) 0 (by omega)
    simp [dot, unitVec] at z
    exact Field.zero_ne_one z
  | succ d ih =>
    by_cases hex : ∃ p, p ≤ d+1 ∧ a p d ≠ 0
    · obtain ⟨p, hp, hn⟩ := hex
      let s (i : Nat) := if i < p then i else i+1
      have lt (i) (hi : i ≤ d) : s i ≤ d+1 := by unfold s; split <;> omega
      have ne (i) : p ≠ s i := by unfold s; split <;> omega
      have inj (i j) : s i = s j ↔ i = j := by unfold s; split <;> split <;> omega
      let r (i : Nat) := a (s i) d * (a p d)⁻¹
      let b (i k : Nat) := a (s i) k - r i * a p k
      have cancel (i) : b i d = 0 := by
        have e := Field.inv_mul_cancel hn
        unfold b r
        grind
      apply ih b (fun j => v (s j))
      intro i hi j hj
      change dot (b i) (v (s j)) d = _
      have H : dot (b i) (v (s j)) (d+1) = unitVec K i j := by
        unfold b
        rw [dot_sub, h (s i) (lt i hi) (s j) (lt j hj), h p hp (s j) (lt j hj)]
        simp [unitVec, ne, inj, Semiring.mul_zero]; grind
      simpa only [dot, cancel, Semiring.zero_mul, Semiring.add_zero] using H
    · apply ih a v
      intro i hi j hj
      have z : a i d = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hex ⟨i, by omega, hn⟩
      simpa only [dot, z, Semiring.zero_mul, Semiring.add_zero] using
        h i (by omega) j (by omega)

/-- Even one family of d+1 separately readable output coordinates precludes
any spanning set of size d, regardless of all other output coordinates. -/
theorem rank_lower (P : (Nat → K) → Nat → K) (d : Nat)
    (x : Nat → Nat → K) (read : Nat → Nat)
    (h : ∀ i, i ≤ d → ∀ j, j ≤ d → P (x i) (read j) = unitVec K i j) :
    ¬RankLE P d := by
  rintro ⟨G,hG⟩
  let a (i : Nat) := Classical.choose (hG (x i))
  apply too_few d a (fun j => G (read j))
  intro i hi j hj
  exact (Classical.choose_spec (hG (x i)) (read j)).trans (h i hi j hj)

/-- The projection retaining the first N modes. -/
def truncate (K : Type u) [Field K] (N : Nat) (x : Nat → K) (i : Nat) :=
  if i < N then x i else 0

theorem truncate_rank (K : Type u) [Field K] (N : Nat) :
    RankEq (truncate K N) N := by
  constructor
  · exact ⟨unitVec K,fun x => ⟨x,fun m => dot_unit x m N⟩⟩
  · intro b hb
    apply rank_lower _ b (unitVec K) id
    intro i _ j hj
    have hj' : j < N := by omega
    simp [truncate, hj']

/-- B is the available budget above the common floor. δ and B are in
integer units, so this includes arbitrary nonnegative rational ratios. -/
def window (K : Type u) [Field K] (δ B : Nat) (x : Nat → K) (i : Nat) :=
  if (i+1)*(i+1)*δ ≤ B then x i else 0

theorem idempotent (K : Type u) [Field K] (δ B : Nat) (x : Nat → K) :
    window K δ B (window K δ B x) = window K δ B x := by
  funext i
  unfold window
  split <;> rfl

theorem linear (δ B : Nat) (x y : Nat → K) (a b : K) :
    window K δ B (fun i => a * x i + b * y i) =
    fun i => a * window K δ B x i + b * window K δ B y i := by
  funext i
  unfold window
  split <;> grind

theorem cutoff_iff {δ : Nat} (hd : δ > 0) (B i : Nat) :
    (i+1)*(i+1)*δ ≤ B ↔ i < Nat.sqrt (B / δ) := by
  rw [← Nat.le_div_iff_mul_le hd]
  let n := B / δ
  constructor
  · intro h
    by_cases hi : i < n.sqrt
    · exact hi
    have le : n.sqrt.succ ≤ i+1 := by omega
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul le le) h))
      (Nat.lt_succ_sqrt n))
  · intro h
    have le : i+1 ≤ n.sqrt := h
    exact Nat.le_trans (Nat.mul_le_mul le le) (Nat.sqrt_le n)

/-- This includes B < δ (empty projection) and B = δ n² (the boundary mode survives). -/
theorem kinetic_rank (K : Type u) [Field K] {δ : Nat} (hd : δ > 0) (B : Nat) :
    RankEq (window K δ B) (Nat.sqrt (B / δ)) := by
  have eq : window K δ B = truncate K (Nat.sqrt (B / δ)) := by
    funext x i
    simp only [window, truncate, cutoff_iff hd]
  rw [eq]
  exact truncate_rank K _

/-- With no momentum cost, even zero excess budget leaves every mode. -/
theorem flat_infinite (K : Type u) [Field K] (B d : Nat) :
    ¬RankLE (window K 0 B) d := by
  apply rank_lower _ d (unitVec K) id
  intro i _ j _
  simp [window]

/-- Keeping the physical excess budget equal to one and choosing the
cost coefficient 1/m² gives rank exactly m. No uniform bound survives. -/
theorem vanishing_cost (K : Type u) [Field K] (m : Nat) (hm : 0 < m) :
    RankEq (window K 1 (m*m)) m := by
  have eq : window K 1 (m*m) = truncate K m := by
    funext x i
    have hi : (i+1)*(i+1)*1 ≤ m*m ↔ i < m := by
      rw [Nat.mul_one]
      constructor
      · intro h
        by_cases k : i < m
        · exact k
        have q : m < i+1 := by omega
        have e := Nat.mul_lt_mul_of_pos_right q hm
        have f := Nat.mul_le_mul_left (i+1) (Nat.le_of_lt q)
        omega
      · intro h
        exact Nat.mul_le_mul h h
    simp only [window, truncate, hi]
  rw [eq]
  exact truncate_rank K m

/-- Even coordinates stand for a free spectator family, odd ones for
the charged channel. Controlling one channel need not control the other. -/
def spectator (K : Type u) [Field K] (δ B : Nat) (x : Nat → K) (i : Nat) :=
  if i % 2 = 0 then x i else if (i/2+1)*(i/2+1)*δ ≤ B then x i else 0

theorem charged_channel (δ B : Nat) (x : Nat → K) (j : Nat) :
    spectator K δ B x (2*j+1) = window K δ B (fun i => x (2*i+1)) j := by
  have index : (2*j+1)/2 = j := by omega
  simp [spectator, window, index]

theorem spectator_infinite (K : Type u) [Field K] (δ B d : Nat) :
    ¬RankLE (spectator K δ B) d := by
  apply rank_lower _ d (fun i => unitVec K (2*i)) (fun j => 2*j)
  intro i _ j _
  have e : 2*i = 2*j ↔ i = j := by omega
  have z : (2*j)%2 = 0 := by omega
  simp [spectator, unitVec, z, e]

example : RankEq (window Rat 4 35) 2 := by
  have e : Nat.sqrt (35 / 4) = 2 := by
    have lo := (cutoff_iff (δ := 4) (by decide) 35 1).mp (by decide)
    have hi := mt (cutoff_iff (δ := 4) (by decide) 35 2).mpr (by decide)
    omega
  exact e ▸ kinetic_rank Rat (δ := 4) (by decide) 35
example : RankEq (window Rat 4 36) 3 := by
  have e : Nat.sqrt (36 / 4) = 3 := by
    have lo := (cutoff_iff (δ := 4) (by decide) 36 2).mp (by decide)
    have hi := mt (cutoff_iff (δ := 4) (by decide) 36 3).mpr (by decide)
    omega
  exact e ▸ kinetic_rank Rat (δ := 4) (by decide) 36
example : RankEq (window Rat 8 0) 0 := kinetic_rank Rat (δ := 8) (by decide) 0
example : ¬RankLE (window Rat 0 0) 1000 := flat_infinite Rat _ _

#print axioms idempotent
#print axioms linear
#print axioms flat_infinite
#print axioms kinetic_rank
#print axioms vanishing_cost
#print axioms charged_channel
#print axioms spectator_infinite
end NullCone.ModeWindow
