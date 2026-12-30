/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Words
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Budget
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Five
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Selection

/-! # Composing the five-coordinate selectors and bounding their total cost -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open Five

theorem plan_budget (h : Fin 5 → Fin d) (p : (Fin d → ℝ) → Prop)
    (f : (Fin d → ℝ) → ℝ) (c : Result → ℕ) (P : Plan)
    (k : ∀ o, Budget (fun x => p x ∧ run (x ∘ h) P = o) (c o) f) :
    Budget p (price c P) f := by
  induction P generalizing p with
  | out u w v => simpa [run,price] using k ⟨u,w,v⟩
  | ask i j l r hl hr =>
    apply Budget.branch (h i) (h j) (hl (p := fun x => p x ∧ x (h i) < x (h j)) ?_)
      (hr (p := fun x => p x ∧ x (h j) ≤ x (h i)) ?_)
    · intro o
      obtain ⟨T,ht,he⟩ := k o
      exact ⟨T,ht,fun x hx => he x ⟨hx.1.1,by simp [run,hx.1.2,hx.2]⟩⟩
    · intro o
      obtain ⟨T,ht,he⟩ := k o
      exact ⟨T,ht,fun x hx => he x ⟨hx.1.1,by simp [run,not_lt.mpr hx.1.2,hx.2]⟩⟩

namespace Layout

variable {g r : ℕ} [NeZero g] (L : Layout d g r)

theorem finish_budget (p : (Fin d → ℝ) → Prop) (y : Fin r) (u v : Fin g → Fin d)
    (h : ∀ x, p x → ∀ m, L.high y m x = x (u m) ∧ L.low y m x = x (v m)) :
    Budget p (4^g) (L.term y) := by
  let V := (univ : Finset (Fin g)).erase 0
  have size : V.card = g-1 := by simp [V]
  have rep (w : Fin g → Fin d) : insert (w 0) (V.image w) = univ.image w := by
    rw [← image_insert]; simp [V]
  have cost : 4^g = 2^V.card * (2^V.card * 4) := by
    rw [size,← mul_assoc,← mul_pow,show 2*2=4 by rfl,← pow_succ,Nat.sub_add_cancel (NeZero.one_le (n := g))]
  rw [cost]
  refine Budget.congr (f := fun x => max 0
    (min (x (L.priv y)) ((insert (u 0) (V.image u)).inf' (insert_nonempty ..) x) -
      (insert (v 0) (V.image v)).sup' (insert_nonempty ..) x)) ?_ ?_
  · refine Budget.scan V u true (u 0)
      (fun a x => max 0 (min (x (L.priv y)) a -
        (insert (v 0) (V.image v)).sup' (insert_nonempty ..) x)) ?_
    intro q i
    exact Budget.scan V v false (v 0) (fun a x => max 0 (min (x (L.priv y)) (x i) - a))
      (fun q j => Budget.clip q _ i j)
  · intro x hx
    have a : (fun m => L.high y m x) = x ∘ u := funext fun m => (h x hx m).1
    have b : (fun m => L.low y m x) = x ∘ v := funext fun m => (h x hx m).2
    simp only [term,upper,lower,rep,inf'_image,sup'_image,a,b]

theorem pair_match (y : Fin r) (m : Fin g) (x : Fin d → ℝ) (o : Result)
    (h : Good (x ∘ L.hub m) o) (he : L.top y m = o.pair) :
    L.high y m x = x (L.hub m o.u) ∧ L.low y m x = x (L.hub m o.v) := by
  constructor
  · apply le_antisymm (inf'_le (x ∘ L.hub m) (show o.u ∈ L.top y m by simp [he,Result.pair]))
    exact le_inf' _ _ fun i hi => h.2.2.2.1 i (he ▸ hi)
  · apply le_antisymm _ (le_sup' (x ∘ L.hub m) (mem_compl.mpr (show o.v ∉ L.top y m by rw [he]; exact h.2.1)))
    exact sup'_le _ _ fun i hi => h.2.2.2.2 i (by rw [← he]; exact mem_compl.mp hi)

theorem mismatch (y : Fin r) (m : Fin g) (x : Fin d → ℝ) (o : Result)
    (h : Good (x ∘ L.hub m) o) (he : L.top y m ≠ o.pair) : L.term y x = 0 := by
  have a : ¬ L.top y m ⊆ o.pair := fun e =>
    he (eq_of_subset_of_card_le e (by rw [L.size,h.1]))
  have b : ¬ o.pair ⊆ L.top y m := fun e =>
    he (eq_of_subset_of_card_le e (by rw [L.size,h.1])).symm
  obtain ⟨i,hi,ni⟩ := not_subset.mp a
  obtain ⟨j,hj,nj⟩ := not_subset.mp b
  exact max_eq_left (sub_nonpos.mpr ((min_le_right ..).trans
    ((L.upper_le y x m hi).trans ((h.2.2.2.2 i ni).trans
      (h.2.2.1.trans ((h.2.2.2.1 j hj).trans (L.le_lower y x m nj)))))))

/-- The unresolved blocks distinguish all remaining candidates. Already
resolved blocks have selected extrema on the current input region. -/
theorem route (V : Finset (Fin g)) (C : Finset (Fin r)) (p : (Fin d → ℝ) → Prop)
    (sep : ∀ y ∈ C, ∀ z ∈ C, (∀ m ∈ V, L.top y m = L.top z m) → y = z)
    (prev : ∀ y ∈ C, ∀ m ∉ V, ∃ u v, ∀ x, p x → L.high y m x = x u ∧ L.low y m x = x v) :
    Budget p (C.card * (8^V.card * 4^g) + 80^V.card) (fun x => ∑ y ∈ C, L.term y x) := by
  classical
  induction V using Finset.induction_on generalizing C p with
  | empty =>
    rcases C.eq_empty_or_nonempty with e|⟨y,hy⟩
    · subst C; simpa using Budget.zero p
    have eq : C = {y} := eq_singleton_iff_unique_mem.mpr ⟨hy,fun z hz => sep z hz y hy (by simp)⟩
    choose u v h using fun m => prev y hy m (by simp)
    have f := L.finish_budget p y u v (fun x hx m => h m x hx)
    rw [eq]
    simpa using f.grow (Nat.le_succ _)
  | @insert m V hm ih =>
    let D := fun o : Result => C.filter fun y => L.top y m = o.pair
    let c := fun o => (D o).card * (8^V.card*4^g) + 80^V.card
    have cost : C.card * (8^(insert m V).card * 4^g) + 80^(insert m V).card = price c plan := by
      unfold c D
      rw [price_add,price_const,eighty,price_filter C (fun y => L.top y m) (fun y => L.size y m),
        card_insert_of_notMem hm,pow_succ,pow_succ]
      ring
    rw [cost]
    apply plan_budget (L.hub m)
    intro o
    let q := fun x : Fin d → ℝ => p x ∧ run (x ∘ L.hub m) plan = o
    have hg (x) (hx : q x) : Good (x ∘ L.hub m) o := hx.2 ▸ good _
    have hsep : ∀ y ∈ D o, ∀ z ∈ D o, (∀ k ∈ V, L.top y k = L.top z k) → y = z := by
      intro y hy z hz e
      apply sep y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
      · exact e k hk
    have hp : ∀ y ∈ D o, ∀ k ∉ V, ∃ u v, ∀ x, q x → L.high y k x = x u ∧ L.low y k x = x v := by
      intro y hy k hk
      by_cases e : k = m
      · subst k
        exact ⟨_,_,fun x hx => L.pair_match y m x o (hg x hx) (mem_filter.mp hy).2⟩
      obtain ⟨u,v,hu⟩ := prev y (mem_filter.mp hy).1 k (by simp [e,hk])
      exact ⟨u,v,fun x hx => hu x hx.1⟩
    refine (ih (D o) q hsep hp).congr ?_
    intro x hx
    exact sum_subset (filter_subset ..) fun y hy hn =>
      L.mismatch y m x o (hg x hx) (fun he => hn (mem_filter.mpr ⟨hy,he⟩))

theorem tree_cost : ∃ T : CTree d, T.eval = L.total ∧ T.leaves ≤ r * 32^g + 80^g := by
  obtain ⟨T,hT,he⟩ := L.route univ univ (fun _ => True)
    (fun _ _ _ _ e => L.inj (funext fun m => e m (mem_univ _))) (by simp)
  refine ⟨T,funext fun x => he x trivial,?_⟩
  simpa [← mul_pow] using hT

end Layout
end ComparisonTree
