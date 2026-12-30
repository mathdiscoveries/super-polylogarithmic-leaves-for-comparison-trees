/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Minimal
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Forced

/-! # Separate path counts for independent coordinates -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}
open scoped Classical

/-- A path persists when each comparison agrees with at least one of two
inputs following that path. -/
theorem mixed_path {T : CTree d} {x z u : Fin d → ℝ} (e : trace T x = trace T z)
    (h : ∀ i j, (u i < u j ↔ x i < x j) ∨ (u i < u j ↔ z i < z j)) :
    trace T u = trace T x := by
  induction T with
  | leaf => rfl
  | node i j _ l r hl hr =>
    specialize h i j
    simp only [trace] at e ⊢
    split_ifs at e ⊢ <;> simp_all

/-- Even an input with the distinguished coordinate at the top must
distinguish it from the coordinates of the minimal set. -/
theorem top_separate {T : CTree d} (hc : Continuous T.eval)
    {S : Finset (Fin d)} {y : Fin d} (hy : y ∉ S)
    (h : marginal T.eval y S ≠ marginal T.eval y ∅)
    {x z : Fin d → ℝ} (hx : ∀ i, i ≠ y → x i < x y)
    (hs : ∀ i ∈ S, ∀ j, j ≠ y → j ∉ S → x j < x i)
    (hz : ∀ i ∈ S, z y < z i) : trace T x ≠ trace T z := by
  intro he
  obtain ⟨t,ht⟩ := (refine_order (bit S) x).exists
  let u := fun i => bit S i + t * x i
  have e : trace T u = trace T x := by
    apply mixed_path he
    intro i j
    dsimp [u]
    rw [ht]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [bit,hi,hj]
    · by_cases e : j = y
      · subst j; simp [bit,hi,hy,not_lt.mpr (hz _ hi).le]
      · simp [bit,hi,hj,not_lt.mpr (hs _ hi _ e hj).le]
    · by_cases e : i = y
      · subst i; simp [bit,hj,hy,hz _ hj]
      · simp [bit,hi,hj,hs _ hj _ e hi]
    · simp [bit,hi,hj]
  have a : (label T u).1 y = marginal T.eval y S := by
    apply label_marginal hc
    · intro i
      dsimp [u]
      rw [ht]
      by_cases hi : i ∈ S
      · simp [bit,hi,hy]
      by_cases ei : i = y
      · simp [ei,hy,bit]
      simp [bit,hi,hy,not_lt.mpr (hx _ ei).le]
    · intro i ei
      by_contra ne
      by_cases hi : i ∈ S
      · exact (show u y < u i from (ht _ _).mpr (.inl (by simp [bit,hi,hy]))).ne ei.symm
      · exact (show u i < u y from (ht _ _).mpr (.inr ⟨by simp [bit,hi,hy],hx _ ne⟩)).ne ei
  apply h
  rw [← a,label_eq e]
  apply label_marginal hc
  · intro i
    by_cases hi : i = y
    · simp [hi]
    simp [not_lt.mpr (hx i hi).le]
  · exact fun i hi => Classical.byContradiction fun ne => (hx i ne).ne hi

/-- The two orders exchange the top set and the distinguished coordinate.
All other independent coordinates are placed at distinct negative levels. -/
def level (Y S : Finset (Fin d)) (y : Fin d) (a : ℝ) (i : Fin d) : ℝ :=
  if i = y then a else if i ∈ S then 2 else if i ∈ Y then -(i.val : ℝ) - 1 else 0

theorem level_upper {Y S : Finset (Fin d)} {y : Fin d} (hy : y ∉ S)
    {x : Fin d → ℝ} (hx : ∀ i j, level Y S y 1 i < level Y S y 1 j → x i < x j)
    {T : CTree d} (hc : Continuous T.eval) :
    (label T x).1 y = marginal T.eval y S := by
  have a (i) (hi : i ∈ S) : x y < x i := hx _ _ (by
    have ne : i ≠ y := by grind
    norm_num [level,ne,hi])
  have b (i) (hi : i ∉ S) (ne : i ≠ y) : x i < x y := hx _ _ (by
    simp [level,ne,hi]; split <;> linarith [(Nat.cast_nonneg (α := ℝ) i.val)])
  apply label_marginal hc
  · intro i
    exact ⟨a i,fun e => Classical.byContradiction fun hi =>
      (b i hi (by rintro rfl; exact lt_irrefl _ e)).not_gt e⟩
  · intro i hi
    by_contra ne
    by_cases he : i ∈ S
    · exact (a _ he).ne hi.symm
    · exact (b _ he ne).ne hi

theorem level_low {Y S : Finset (Fin d)} {y i : Fin d} (hi : i ∈ Y) (ne : i ≠ y)
    (hs : Disjoint S Y) {a : ℝ} (ha : 0 < a)
    {x : Fin d → ℝ} (hx : ∀ i j, level Y S y a i < level Y S y a j → x i < x j) :
    (∀ j, j ∉ Y → x i < x j) ∧ (∀ j, x j = x i → j = i) := by
  have ei : level Y S y a i = -(i.val : ℝ) - 1 := by
    simp [level,ne,hi,disjoint_left.mp hs.symm hi]
  have h : level Y S y a i < 0 := by rw [ei]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  constructor
  · intro j hj
    apply hx
    refine h.trans_le ?_
    simp [level,hj]; split_ifs <;> linarith
  · intro j hj
    have e : level Y S y a j = level Y S y a i := le_antisymm
      (le_of_not_gt fun e => (hx _ _ e).ne hj.symm)
      (le_of_not_gt fun e => (hx _ _ e).ne hj)
    rw [ei] at e h
    unfold level at e
    split_ifs at e <;> try linarith
    apply Fin.ext
    exact_mod_cast (show (j.val : ℝ) = i.val by linarith)

/-- Paths used on either side of the distinguished set. -/
def both (T : CTree d) (Y S : Finset (Fin d)) (y : Fin d) :=
  slice T (level Y S y 1) ∪ slice T (level Y S y 3)

theorem both_separate {T : CTree d} (hc : Continuous T.eval)
    {Y S : Finset (Fin d)} {y : Fin d} (hy : y ∈ Y) (hs : Disjoint S Y)
    (h : marginal T.eval y S ≠ marginal T.eval y ∅)
    {z : Fin d → ℝ} (hz : ∀ j, j ∈ S → z y < z j)
    (he : (label T z).1 y = marginal T.eval y ∅) : trace T z ∉ both T Y S y := by
  have hn := disjoint_left.mp hs.symm hy
  intro e
  rcases mem_union.mp e with e|e
  · obtain ⟨x,hx,he'⟩ := (mem_filter.mp e).2
    apply h
    rw [← level_upper hn hx hc,label_eq he',he]
  · obtain ⟨x,hx,he'⟩ := (mem_filter.mp e).2
    refine top_separate hc hn h (x := x) ?_ ?_ hz he'
    · intro i hi
      apply hx
      simp [level,hi]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
    · intro i hi j hj hj'
      have ne : i ≠ y := by grind
      apply hx
      simp [level,ne,hi,hj,hj']; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]

theorem both_disjoint {T : CTree d} (hc : Continuous T.eval)
    {Y S R A : Finset (Fin d)} {y v : Fin d} (hy : y ∈ Y) (hne : y ≠ v)
    (hs : Disjoint S Y) (hr : Disjoint R Y)
    (h : marginal T.eval y S ≠ marginal T.eval y ∅)
    (ha : ∀ j, (interactionGraph T.eval).Adj y j → j ∈ A) (hd : Disjoint A Y)
    (he : marginal T.eval y A = marginal T.eval y ∅) :
    Disjoint (both T Y S y) (both T Y R v) := by
  have aux (a : ℝ) (ha' : 0 < a) : Disjoint (both T Y S y) (slice T (level Y R v a)) := by
    apply disjoint_right.mpr
    intro p hp
    obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hp).2
    obtain ⟨hu,hu'⟩ := level_low hy hne hr ha' hz
    apply both_separate hc hy hs h (fun j hj => hu j (disjoint_left.mp hs hj))
    let U := univ.filter fun j => z y < z j
    have sub : A ⊆ U := fun j hj => mem_filter.mpr
      ⟨mem_univ _,hu j (disjoint_left.mp hd hj)⟩
    rw [label_marginal hc z y U (by simp [U]) hu',marginal_local y A U ha
      (by simp [U]),inter_eq_right.mpr sub,he]
  exact disjoint_union_right.mpr ⟨aux 1 (by norm_num),aux 3 (by norm_num)⟩

theorem both_card {T : CTree d} (hc : Continuous T.eval)
    {Y S : Finset (Fin d)} {y : Fin d} (hy : y ∈ Y) (hs : Disjoint S Y)
    (h : marginal T.eval y S ≠ marginal T.eval y ∅)
    (hmin : ∀ U, U ⊂ S → marginal T.eval y U = marginal T.eval y ∅) :
    2 ^ (S.card + 1) ≤ (both T Y S y).card ^ 2 := by
  have hn := disjoint_left.mp hs.symm hy
  have neg (i : Fin d) : -(i.val : ℝ) - 1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have e (i j : Fin d) : level Y S y 1 i = level Y S y 1 j ↔
      level Y S y 3 i = level Y S y 3 j := by
    unfold level
    split_ifs <;> first | simp; done | constructor <;> intro <;> linarith [neg i,neg j]
  have a (i) (hi : i ∈ S) : i ≠ y := by grind
  have ht (i) (hi : i ≠ y) : level Y S y 3 i < level Y S y 3 y := by
    simp [level,hi]; split_ifs <;> linarith [neg i]
  have prod := minimal_product hc hn h hmin (level Y S y 1) (level Y S y 3)
    (fun i j => (e i j).mp) (fun i j => (e i j).mpr)
    (by intro i hi j; simp [level,a i hi,hi]; split_ifs <;> linarith [neg j])
    (by intro i hi j hj; simp [level,a i hi,hi,hj]; split_ifs <;> linarith [neg j])
    ht (by
      intro i j he hi
      by_contra hj
      simp [level,a i hi,hi,hj] at he
      split_ifs at he <;> linarith [neg j])
  have dis : Disjoint (slice T (level Y S y 1)) (slice T (level Y S y 3)) := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hp).2
    obtain ⟨z,hz,ez⟩ := (mem_filter.mp hp').2
    apply h
    rw [← level_upper hn hx hc,← label_eq ez]
    apply label_marginal hc
    · intro j
      by_cases hj : j = y
      · simp [hj]
      simp [not_lt.mpr (hz _ _ (ht j hj)).le]
    · exact fun j hj => Classical.byContradiction fun ne => (hz _ _ (ht j ne)).ne hj
  have pos : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by rintro rfl; exact h rfl))
  rw [both,card_union_of_disjoint dis,show S.card + 1 = S.card - 1 + 2 by omega,pow_add]
  generalize (slice T (level Y S y 1)).card = u at *
  generalize (slice T (level Y S y 3)).card = v at *
  exact le_trans (by linarith) (four_mul_le_sq_add u v)

end ComparisonTree
