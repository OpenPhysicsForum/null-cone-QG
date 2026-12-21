/-!
# Finite diamond argument (v5)

This file uses Lean's ordered-field interfaces in Init. The scalar statements
are polymorphic. Index types need neither an enumeration nor decidable equality.
-/

namespace GeneralRelativity.CausalDiamond.Sewing

open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

/-- C030, after the corner Cauchy–Schwarz and focusing inequalities.
`a` is the integrated area radius and `π` is the circle constant. -/
theorem area_bound_of_clock {A a clock ℓ ε π : R} (hπ : 0 ≤ π) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hε : ε < 1) (hCS : a ^ 2 ≤ 4 * π * A)
    (hfocus : (1 - ε) * A ≤ clock * a) (hclock : clock ≤ ℓ) :
    A ≤ 4 * π * ℓ ^ 2 / (1 - ε) ^ 2 := by
  have hcap := OrderedAdd.sub_pos_iff.mpr hε
  rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_mul_le _ _
    (OrderedRing.sq_pos (Preorder.ne_of_gt hcap))]
  have h := le_trans hfocus (OrderedRing.mul_le_mul_of_nonneg_right hclock ha)
  have hbase := OrderedRing.mul_nonneg (le_of_lt hcap) hA
  have hs : ((1 - ε) * A) * ((1 - ε) * A) ≤ (ℓ * a) * (ℓ * a) :=
    le_trans (OrderedRing.mul_le_mul_of_nonneg_right h hbase)
      (OrderedRing.mul_le_mul_of_nonneg_left h (le_trans hbase h))
  have hsq := OrderedRing.mul_le_mul_of_nonneg_left hCS
    (OrderedRing.sq_nonneg (a := ℓ))
  have hmul : A * (1 - ε) ^ 2 * A ≤ 4 * π * ℓ ^ 2 * A := by
    calc
      _ = ((1 - ε) * A) * ((1 - ε) * A) := by grind -linarith
      _ ≤ (ℓ * a) * (ℓ * a) := hs
      _ = ℓ ^ 2 * a ^ 2 := by grind -linarith
      _ ≤ ℓ ^ 2 * (4 * π * A) := hsq
      _ = _ := by grind -linarith
  rcases PartialOrder.le_iff_lt_or_eq.mp hA with hpos | hzero
  · exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp hmul
  · rw [← hzero, Semiring.zero_mul]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg 4)
      hπ) OrderedRing.sq_nonneg

/-- Finiteness of the index type of a complete orthonormal basis, expressed
without depending on any particular Hilbert-space library. -/
def FiniteBasis (ι : Type v) : Prop :=
  ∃ n : Nat, ∃ f : ι → Fin n, Function.Injective f

variable {ι : Type v} {κ : Type w}

/-- A finite list covering a basis gives an actual injection into `Fin n`. -/
theorem finiteBasis_of_cover (L : List ι) (h : ∀ i, i ∈ L) : FiniteBasis ι := by
  classical
  have hi : ∀ i : ι, L.idxOf i < L.length := fun i => List.idxOf_lt_length_iff.mpr (h i)
  let f : ι → Fin L.length := fun i => ⟨L.idxOf i, hi i⟩
  have hf : ∀ i, L.get (f i) = i := fun i => List.getElem_idxOf (hi i)
  exact ⟨L.length, f, fun i j eq => (hf i).symm.trans ((congrArg L.get eq).trans (hf j))⟩

/-- Unnormalized gluing along the inclusion net of finite subsets. A list
is a presentation of a subset. Repetitions are excluded and the estimate
holds for every enumeration, including for uncountable index types. -/
def Sews (cut : List κ → R) (uncut : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ base : List κ, base.Nodup ∧
    ∀ F : List κ, F.Nodup → base ⊆ F →
      uncut - ε < cut F ∧ cut F < uncut + ε

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Positive uncut amplitude forces an entire positive tail. -/
theorem Sews.positive_tail {cut : List κ → R} {uncut : R}
    (h : Sews cut uncut) (hp : 0 < uncut) :
    ∃ base : List κ, base.Nodup ∧ ∀ F : List κ, F.Nodup → base ⊆ F → 0 < cut F := by
  obtain ⟨base, hb, htail⟩ := h uncut hp
  refine ⟨base, hb, fun F hf hs => ?_⟩
  have hlo := (htail F hf hs).1
  simpa [AddCommGroup.sub_self] using hlo

/-- v5, eq. `bfent:shear-cycle-contradiction`. Only the trace of the
positive collar weight is a sum of diagonal terms. The boost response
can depend on the entire cut, including its off-diagonal correlations. -/
def shiftedCut (weight : ι → R) (D : List ι → R) (δ : R) (F : List ι) : R :=
  (F.map weight).sum * (D F - δ / 2)

theorem shiftedCut_nonpos {weight : ι → R} {D : List ι → R} {δ : R}
    (hw : ∀ i, 0 ≤ weight i) {F : List ι} (hD : F ≠ [] → D F ≤ δ / 2) :
    shiftedCut weight D δ F ≤ 0 := by
  have hsum (L : List ι) : 0 ≤ (L.map weight).sum := by
    induction L with
    | nil => exact le_refl _
    | cons i L ih =>
      simpa [AddCommMonoid.zero_add] using OrderedAdd.add_le_add (hw i) ih
  by_cases h : F = []
  · simp [shiftedCut, h, Semiring.zero_mul]
  · exact OrderedRing.mul_nonpos_of_nonneg_of_nonpos (hsum F) (by have := hD h; grind)

/-- The cycles cover the basis and every finite subfamily contains each
selected basis vector exactly once. -/
def CyclePartition (cycles : κ → List ι) : Prop :=
  (∀ i, ∃ c, i ∈ cycles c) ∧ ∀ F : List κ, F.Nodup → (F.flatMap cycles).Nodup

/-- C034 for the cycle net of v5 (main.tex 2543–2577). In the putative
infinite case C033 supplies a complete partition with uniformly small
response. Only this partition needs to obey unnormalized gluing. -/
theorem finite_of_cycle_sewing {weight : ι → R} {D : List ι → R}
    {δ uncutResponse normSq : R} (hw : ∀ i, 0 ≤ weight i)
    (hn : 0 < normSq) (hD : δ / 2 < uncutResponse)
    (cycles : κ → List ι)
    (hcycles : ¬ FiniteBasis ι → CyclePartition cycles ∧
      ∀ F : List κ, F.Nodup → F.flatMap cycles ≠ [] → D (F.flatMap cycles) ≤ δ / 2)
    (hsew : CyclePartition cycles →
      Sews (fun F => shiftedCut weight D δ (F.flatMap cycles))
        (normSq * (uncutResponse - δ / 2))) : FiniteBasis ι := by
  apply Classical.byContradiction
  intro hinfinite
  obtain ⟨hcomplete, hsmall⟩ := hcycles hinfinite
  have hpos := OrderedRing.mul_pos hn (OrderedAdd.sub_pos_iff.mpr hD)
  obtain ⟨F, hF, htail⟩ := (hsew hcomplete).positive_tail hpos
  exact not_le_of_gt (htail F hF (fun _ h => h)) (shiftedCut_nonpos hw (hsmall F hF))

/-- In a finite partition of an infinite basis there is a bin supplying
a fresh vector beyond every finite exclusion list. -/
theorem inexhaustible_bin {n : Nat} (bin : ι → Fin n) (hi : ¬ FiniteBasis ι) :
    ∃ b : Fin n, ∀ avoid : List ι, ∃ i : ι, i ∉ avoid ∧ bin i = b := by
  classical
  apply Classical.byContradiction
  intro h
  have hfinite : ∀ b : Fin n, ∃ L : List ι, ∀ i, bin i = b → i ∈ L := by
    intro b
    apply Classical.byContradiction
    intro hb
    apply h
    refine ⟨b, fun avoid => ?_⟩
    apply Classical.byContradiction
    intro hx
    apply hb
    exact ⟨avoid, fun i heq => Classical.byContradiction fun hn => hx ⟨i, hn, heq⟩⟩
  let L := fun b => Classical.choose (hfinite b)
  apply hi
  apply finiteBasis_of_cover ((List.finRange n).flatMap L)
  intro i
  exact List.mem_flatMap.mpr ⟨bin i, List.mem_finRange _, Classical.choose_spec
    (hfinite (bin i)) i rfl⟩

/-- Add any prescribed number of distinct fresh states from the chosen bin,
preserving all basis vectors in a finite starting cut. -/
theorem fresh_extension {n : Nat} {bin : ι → Fin n} {b : Fin n}
    (hfresh : ∀ avoid : List ι, ∃ i : ι, i ∉ avoid ∧ bin i = b)
    {base : List ι} (hb : base.Nodup) (k : Nat) :
    ∃ extra : List ι, (extra ++ base).Nodup ∧ extra.length = k ∧ ∀ i ∈ extra, bin i = b := by
  induction k with
  | zero => exact ⟨[], hb, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨extra, hnd, hlen, hall⟩ := ih
    obtain ⟨i, hnew, hi⟩ := hfresh (extra ++ base)
    exact ⟨i :: extra, List.nodup_cons.mpr ⟨hnew, hnd⟩, by simp [hlen], by simpa [hi] using hall⟩

/-- Alternative C034 with full finite-subset gluing. This hypothesis is
stronger than gluing along one cycle partition. It avoids assuming the
existence of that partition or choosing a countable exhaustion. The spread
estimate is only needed once a single bin dominates by a fixed factor. -/
theorem finite_of_binned_sewing {n : Nat} (bin : ι → Fin n) (k : Nat)
    {weight : ι → R} {D : List ι → R} {δ uncutResponse normSq : R}
    (hw : ∀ i, 0 ≤ weight i) (hn : 0 < normSq) (hD : δ / 2 < uncutResponse)
    (hspread : ∀ (b : Fin n) (extra base : List ι), (extra ++ base).Nodup →
      (∀ i ∈ extra, bin i = b) → k * base.length ≤ extra.length →
      extra ++ base ≠ [] → D (extra ++ base) ≤ δ / 2)
    (hsew : Sews (shiftedCut weight D δ) (normSq * (uncutResponse - δ / 2))) :
    FiniteBasis ι := by
  apply Classical.byContradiction
  intro hi
  obtain ⟨b, hfresh⟩ := inexhaustible_bin bin hi
  have hp := OrderedRing.mul_pos hn (OrderedAdd.sub_pos_iff.mpr hD)
  obtain ⟨base, hb, htail⟩ := hsew.positive_tail hp
  obtain ⟨extra, hd, hlen, hall⟩ := fresh_extension hfresh hb (k * base.length)
  have hsmall := hspread b extra base hd hall (le_of_eq hlen.symm)
  have hpos := htail (extra ++ base) hd (List.subset_append_right _ _)
  exact not_le_of_gt hpos (shiftedCut_nonpos hw hsmall)

attribute [local instance] Semiring.natCast

omit [LawfulOrderLT R] in
private theorem sum_le_count {f : ι → R} {x : R} {L : List ι}
    (h : ∀ i ∈ L, f i ≤ x) : (L.map f).sum ≤ (L.length : R) * x := by
  induction L with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul]
  | cons i L ih =>
    have hs := OrderedAdd.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Semiring.natCast_succ]
    exact le_trans hs (le_of_eq (by grind -linarith))

omit [LawfulOrderLT R] in
private theorem count_le_sum {f : ι → R} {x : R} (h : ∀ i, x ≤ f i) (L : List ι) :
    (L.length : R) * x ≤ (L.map f).sum := by
  induction L with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul]
  | cons i L ih =>
    have hs := OrderedAdd.add_le_add (h i) ih
    simp only [List.length_cons, List.map_cons, List.sum_cons, Semiring.natCast_succ]
    exact le_trans (le_of_eq (by grind -linarith)) hs

/-- Finite cut estimate in C033. The squared boost bound has its denominator
cleared. `moment i` is the diagonal contribution to the unnormalized second
moment about the chosen band center. A narrow band gives the bound `near`
on the added labels. Bounded total area gives `far` on the original cut.
Neither eigenvectors nor a countable basis are required. -/
theorem small_response_of_variance {weight moment : ι → R} {D c K t near far : R}
    {k : Nat} {extra base : List ι}
    (hc : 0 < c) (hw : ∀ i, c ≤ weight i) (ht : 0 ≤ t)
    (hn : ∀ i ∈ extra, K ^ 2 * moment i ≤ near)
    (hf : ∀ i ∈ base, K ^ 2 * moment i ≤ far)
    (hband : near ≤ c * t ^ 2) (hratio : far ≤ (k : R) * (c * t ^ 2 - near))
    (hcount : k * base.length ≤ extra.length) (hne : extra ++ base ≠ [])
    (hboost : ((extra ++ base).map weight).sum * D ^ 2 ≤
      ((extra ++ base).map (fun i => K ^ 2 * moment i)).sum) :
    D ≤ t := by
  have hcount' := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hcount
  rw [Semiring.natCast_mul] at hcount'
  have hfar : (base.length : R) * far ≤ (extra.length : R) * (c * t ^ 2 - near) := by
    calc
      _ ≤ (base.length : R) * (k * (c * t ^ 2 - near)) :=
        OrderedRing.mul_le_mul_of_nonneg_left hratio OrderedRing.natCast_nonneg
      _ = ((k : R) * base.length) * (c * t ^ 2 - near) := by grind -linarith
      _ ≤ _ := OrderedRing.mul_le_mul_of_nonneg_right hcount'
        (OrderedAdd.sub_nonneg_iff.mpr hband)
  have hsum : ((extra ++ base).map (fun i => K ^ 2 * moment i)).sum ≤
      (extra.length : R) * (c * t ^ 2) := by
    letI : LeftIdentity (fun x y : R => x + y) 0 := ⟨⟩
    letI : LawfulLeftIdentity (fun x y : R => x + y) 0 := ⟨AddCommMonoid.zero_add⟩
    letI : Associative (fun x y : R => x + y) := ⟨AddCommMonoid.add_assoc⟩
    rw [List.map_append, List.sum_append]
    have hnear := sum_le_count (f := fun i => K ^ 2 * moment i) hn
    have hrest := sum_le_count (f := fun i => K ^ 2 * moment i) hf
    exact le_trans (OrderedAdd.add_le_add hnear (le_trans hrest hfar))
      (le_of_eq (by grind -linarith))
  have hweight := count_le_sum hw (extra ++ base)
  have hlen := OrderedRing.natCast_le_natCast_of_le (R := R) _ _
    (show extra.length ≤ (extra ++ base).length by simp)
  have hwt := le_trans (OrderedRing.mul_le_mul_of_nonneg_right hlen (le_of_lt hc)) hweight
  have hwtpos : 0 < ((extra ++ base).map weight).sum := by
    have hpos : 1 ≤ (extra ++ base).length := List.length_pos_iff.mpr hne
    have hcast := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hpos
    rw [Semiring.natCast_one] at hcast
    exact lt_of_lt_of_le
      (OrderedRing.mul_pos (lt_of_lt_of_le OrderedRing.zero_lt_one hcast) hc) hweight
  have hs : D ^ 2 ≤ t ^ 2 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hwtpos).mp
    rw [← Semiring.mul_assoc] at hsum
    exact le_trans (le_trans hboost hsum)
      (OrderedRing.mul_le_mul_of_nonneg_right hwt OrderedRing.sq_nonneg)
  apply LinearOrder.le_of_not_lt
  intro h
  have htD := lt_of_le_of_lt ht h
  have hlt := lt_of_le_of_lt (OrderedRing.mul_le_mul_of_nonneg_right (le_of_lt h) ht)
    (OrderedRing.mul_lt_mul_of_pos_left h htD)
  have hlt' : t ^ 2 < D ^ 2 := by
    rw [show t ^ 2 = t * t by grind -linarith, show D ^ 2 = D * D by grind -linarith]
    exact hlt
  exact not_le_of_gt hlt' hs

/-- C033–C034 with the finite-cut variance inequalities as inputs. The
physical inputs are the positive lower collar weight, the second moment
estimates, the boost bound, the separated uncut response and full
unnormalized gluing. The finite-subset concentration argument is proved. -/
theorem finite_of_variance_sewing {n : Nat} (bin : ι → Fin n) (k : Nat)
    {weight : ι → R} {moment : Fin n → ι → R} {D : List ι → R}
    {δ uncutResponse normSq c K near far : R}
    (hc : 0 < c) (hw : ∀ i, c ≤ weight i) (ht : 0 ≤ δ / 2)
    (hn : ∀ i, K ^ 2 * moment (bin i) i ≤ near)
    (hf : ∀ b i, K ^ 2 * moment b i ≤ far)
    (hband : near ≤ c * (δ / 2) ^ 2)
    (hratio : far ≤ (k : R) * (c * (δ / 2) ^ 2 - near))
    (hboost : ∀ b (F : List ι), F.Nodup → F ≠ [] →
      (F.map weight).sum * (D F) ^ 2 ≤ (F.map (fun i => K ^ 2 * moment b i)).sum)
    (hpos : 0 < normSq) (hD : δ / 2 < uncutResponse)
    (hsew : Sews (shiftedCut weight D δ) (normSq * (uncutResponse - δ / 2))) :
    FiniteBasis ι := by
  refine finite_of_binned_sewing bin k (fun i => le_trans (le_of_lt hc) (hw i)) hpos hD ?_ hsew
  intro b extra base hnd hall hcount hne
  apply small_response_of_variance hc hw ht _ (fun i _ => hf b i) hband hratio hcount hne
    (hboost b _ hnd hne)
  intro i hi
  rw [← hall i hi]
  exact hn i

/-- Every tail of a complete cycle net on an infinite basis has finite cuts
of arbitrarily large rank. A fresh basis label supplies a fresh cycle. -/
theorem CyclePartition.arbitrarily_large {cycles : κ → List ι}
    (hc : CyclePartition cycles) (hi : ¬ FiniteBasis ι)
    {base : List κ} (hb : base.Nodup) (n : Nat) :
    ∃ F : List κ, F.Nodup ∧ base ⊆ F ∧ n ≤ (F.flatMap cycles).length := by
  induction n with
  | zero => exact ⟨base, hb, fun _ h => h, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨F, hF, hs, hlen⟩ := ih
    have hfresh : ∃ i, i ∉ F.flatMap cycles := by
      apply Classical.byContradiction
      intro h
      exact hi (finiteBasis_of_cover _ fun i => Classical.byContradiction fun hx => h ⟨i, hx⟩)
    obtain ⟨i, hiF⟩ := hfresh
    obtain ⟨j, hij⟩ := hc.1 i
    have hj : j ∉ F := fun hm => hiF (List.mem_flatMap.mpr ⟨j, hm, hij⟩)
    have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hij)
    refine ⟨j :: F, List.nodup_cons.mpr ⟨hj, hF⟩, List.subset_cons_of_subset _ hs, ?_⟩
    rw [List.flatMap_cons, List.length_append]
    omega

/-- A uniform negative gap forces arbitrarily negative amplitudes on every
tail. A single cut-independent lower bound therefore suffices to force a
finite basis. This version requires no uncut value and no convergence.

The shift is `t`, written as `(2 * t) / 2` in `shiftedCut`. The hypothesis
`hArch` expresses the Archimedean property of the scalar field. -/
theorem finite_of_cycle_lower_bound {weight : ι → R} {D : List ι → R} {c t : R}
    (hArch : ∀ x y : R, 0 < x → ∃ n : Nat, y < (n : R) * x)
    (hc : 0 < c) (hw : ∀ i, c ≤ weight i) (ht : 0 < t)
    (cycles : κ → List ι)
    (hcycles : ¬ FiniteBasis ι → CyclePartition cycles ∧
      ∀ F : List κ, F.Nodup → F.flatMap cycles ≠ [] → D (F.flatMap cycles) ≤ t / 2)
    (hlower : CyclePartition cycles → ∃ (B : R) (base : List κ), base.Nodup ∧
      ∀ F : List κ, F.Nodup → base ⊆ F → B ≤ shiftedCut weight D (2 * t) (F.flatMap cycles)) :
    FiniteBasis ι := by
  apply Classical.byContradiction
  intro hi
  obtain ⟨hcomplete, hsmall⟩ := hcycles hi
  obtain ⟨B, base, hb, htail⟩ := hlower hcomplete
  have htwo : (0 : R) < 2 := by grind
  have hinv := Field.mul_inv_cancel (Preorder.ne_of_gt htwo)
  have hhalf : 0 < t / 2 := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos ht (Field.IsOrdered.inv_pos_iff.mpr htwo)
  have hshift : 2 * t / 2 = t := by rw [Field.div_eq_mul_inv]; grind -linarith
  have hsum : t / 2 + t / 2 = t := by rw [Field.div_eq_mul_inv]; grind -linarith
  obtain ⟨n, hn⟩ := hArch (c * (t / 2)) (-B) (OrderedRing.mul_pos hc hhalf)
  obtain ⟨F, hF, hs, hlen⟩ := hcomplete.arbitrarily_large hi hb (n + 1)
  let L := F.flatMap cycles
  have hne : L ≠ [] := List.length_pos_iff.mp (Nat.lt_of_succ_le (Nat.le_trans
    (Nat.succ_le_succ (Nat.zero_le n)) hlen))
  have hresp : D L ≤ t / 2 := hsmall F hF hne
  have hgap : D L - t ≤ -(t / 2) := by grind
  have hlen' := OrderedRing.natCast_le_natCast_of_le (R := R) _ _
    (show n ≤ L.length from Nat.le_trans (Nat.le_succ n) hlen)
  have hweight := le_trans (OrderedRing.mul_le_mul_of_nonneg_right hlen' (le_of_lt hc))
    (count_le_sum hw L)
  have hnonneg := le_trans (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (le_of_lt hc)) hweight
  have hcut : shiftedCut weight D (2 * t) L ≤ -((n : R) * (c * (t / 2))) := by
    unfold shiftedCut
    rw [hshift]
    calc
      _ ≤ (L.map weight).sum * -(t / 2) :=
        OrderedRing.mul_le_mul_of_nonneg_left hgap hnonneg
      _ ≤ ((n : R) * c) * -(t / 2) :=
        OrderedRing.mul_le_mul_of_nonpos_right hweight (by grind)
      _ = _ := by rw [Ring.mul_neg, Semiring.mul_assoc]
  have hle := le_trans (htail F hF hs) hcut
  grind

#print axioms area_bound_of_clock
#print axioms finite_of_cycle_sewing
#print axioms finite_of_binned_sewing
#print axioms small_response_of_variance
#print axioms finite_of_variance_sewing
#print axioms finite_of_cycle_lower_bound

end GeneralRelativity.CausalDiamond.Sewing
