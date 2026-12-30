/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Selector

/-! # Leaf counts for the selector on five coordinates -/

@[expose] public noncomputable section
namespace ComparisonTree
namespace Five
open Finset Plan

theorem eighty : price (fun _ => 1) plan = 80 := by
  simp only [plan,second,duel,finish,price]
  <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem eight (A : Finset (Fin 5)) (h : A.card = 2) :
    price (fun o => if A = o.pair then 1 else 0) plan = 8 := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h
  have all : ∀ i j : Fin 5, i ≠ j →
      price (fun o => if (i = o.u ∧ j = o.w) ∨ (i = o.w ∧ j = o.u)
        then 1 else 0) plan = 8 := by
    simp only [plan,second,duel,finish,price]
    decide
  have eq (o : Result) : ({a,b} : Finset _) = o.pair ↔
      (a = o.u ∧ b = o.w) ∨ (a = o.w ∧ b = o.u) := by
    constructor
    · intro h
      have ha : a ∈ o.pair := by rw [← h]; simp
      have hb : b ∈ o.pair := by rw [← h]; simp
      simp only [Result.pair,mem_insert,mem_singleton] at ha hb
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · exact Finset.pair_comm _ _
  simp only [eq]
  exact all a b ne

theorem price_const (n : ℕ) (p : Plan) : price (fun _ => n) p = price (fun _ => 1) p * n := by
  induction p <;> simp_all [price,add_mul]

theorem price_add (f g : Result → ℕ) (p : Plan) :
    price (fun o => f o + g o) p = price f p + price g p := by
  induction p <;> simp_all [price] <;> omega

theorem price_filter {α : Type} (C : Finset α) (A : α → Finset (Fin 5))
    (ha : ∀ y, (A y).card = 2) (n : ℕ) :
    price (fun o => (C.filter fun y => A y = o.pair).card * n) plan = C.card * (8*n) := by
  classical
  have dist (p : Plan) : price (fun o => (C.filter fun y => A y = o.pair).card * n) p =
      ∑ y ∈ C, price (fun o => if A y = o.pair then 1 else 0) p * n := by
    induction p with
    | out => simp [price,← sum_mul,← sum_filter]
    | ask _ _ _ _ hl hr => simp only [price,hl,hr,add_mul,sum_add_distrib]
  rw [dist]
  simp [fun y => eight (A y) (ha y)]

end Five
end ComparisonTree
