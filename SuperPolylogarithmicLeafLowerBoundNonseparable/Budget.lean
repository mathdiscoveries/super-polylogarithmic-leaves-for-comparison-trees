/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Tactic.Ring

/-! # Trees with an explicit budget for selecting extrema -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- A tree need only agree on the inputs routed to its subtree. -/
def Budget (p : (Fin d → ℝ) → Prop) (n : ℕ) (f : (Fin d → ℝ) → ℝ) :=
  ∃ T : CTree d, T.leaves ≤ n ∧ ∀ x, p x → T.eval x = f x

namespace Budget
variable {p : (Fin d → ℝ) → Prop} {n m : ℕ} {f : (Fin d → ℝ) → ℝ}

theorem grow (h : Budget p n f) (hle : n ≤ m) : Budget p m f := by
  obtain ⟨T,ht,e⟩ := h
  exact ⟨T,ht.trans hle,e⟩

theorem congr {g : (Fin d → ℝ) → ℝ} (h : Budget p n f) (he : ∀ x, p x → f x = g x) :
    Budget p n g := by
  obtain ⟨T,ht,e⟩ := h
  exact ⟨T,ht,fun x hx => (e x hx).trans (he x hx)⟩

theorem branch (i j : Fin d) (hl : Budget (fun x => p x ∧ x i < x j) n f)
    (hr : Budget (fun x => p x ∧ x j ≤ x i) m f) : Budget p (n+m) f := by
  obtain ⟨L,hL,eL⟩ := hl
  obtain ⟨R,hR,eR⟩ := hr
  by_cases h : i = j
  · subst j
    exact ⟨R,by omega,fun x hx => eR x ⟨hx,le_rfl⟩⟩
  refine ⟨.node i j h L R,Nat.add_le_add hL hR,?_⟩
  intro x hx
  rw [CTree.eval]
  split
  · next h => exact eL x ⟨hx,h⟩
  · next h => exact eR x ⟨hx,le_of_not_gt h⟩

theorem zero (p : (Fin d → ℝ) → Prop) : Budget p 1 (fun _ => 0) :=
  ⟨.leaf 0 0,le_rfl,by simp [CTree.eval]⟩

theorem diff (p : (Fin d → ℝ) → Prop) (i j : Fin d) :
    Budget p 1 (fun x => x i - x j) := by
  refine ⟨.leaf (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)) 0,le_rfl,?_⟩
  simp [CTree.eval, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem posdiff (p : (Fin d → ℝ) → Prop) (i j : Fin d) :
    Budget p 2 (fun x => max 0 (x i - x j)) := by
  refine branch (n:=1) (m:=1) i j ((zero _).congr ?_) ((diff _ i j).congr ?_)
  · exact fun x hx => (max_eq_left (sub_nonpos.mpr hx.2.le)).symm
  · exact fun x hx => (max_eq_right (sub_nonneg.mpr hx.2)).symm

theorem clip (p : (Fin d → ℝ) → Prop) (y u v : Fin d) :
    Budget p 4 (fun x => max 0 (min (x y) (x u) - x v)) := by
  refine branch (n:=2) (m:=2) y u ((posdiff _ y v).congr ?_) ((posdiff _ u v).congr ?_)
  · exact fun x hx => by rw [min_eq_left hx.2.le]
  · exact fun x hx => by rw [min_eq_right hx.2]

/-- Scan the remaining coordinates with an incumbent minimum or maximum. -/
theorem scan {α : Type} (V : Finset α) (u : α → Fin d) (low : Bool) (i : Fin d)
    (k : ℝ → (Fin d → ℝ) → ℝ)
    (hk : ∀ (q : (Fin d → ℝ) → Prop) j, Budget q n (fun x => k (x j) x)) :
    Budget p (2^V.card*n) (fun x =>
      k (if low then (insert i (V.image u)).inf' (insert_nonempty ..) x
        else (insert i (V.image u)).sup' (insert_nonempty ..) x) x) := by
  classical
  induction V using Finset.induction_on generalizing i p with
  | empty => simpa using hk p i
  | @insert a V ha ih =>
    rw [card_insert_of_notMem ha,pow_succ,mul_right_comm,mul_two]
    simp only [image_insert]
    cases low
    · refine branch i (u a) ((ih (i:=u a)).congr ?_) ((ih (i:=i)).congr ?_)
      · intro x hx
        simp only [Bool.false_eq_true,↓reduceIte,sup'_insert (insert_nonempty ..)]
        rw [sup_eq_right.mpr (hx.2.le.trans (le_sup' x (mem_insert_self ..)))]
      · intro x hx
        simp only [insert_comm i (u a)]
        simp only [Bool.false_eq_true,↓reduceIte,sup'_insert (insert_nonempty ..)]
        rw [sup_eq_right.mpr (hx.2.trans (le_sup' x (mem_insert_self ..)))]
    · refine branch i (u a) ((ih (i:=i)).congr ?_) ((ih (i:=u a)).congr ?_)
      · intro x hx
        simp only [insert_comm i (u a)]
        simp only [↓reduceIte,inf'_insert (insert_nonempty ..)]
        rw [inf_eq_right.mpr ((inf'_le x (mem_insert_self ..)).trans hx.2.le)]
      · intro x hx
        simp only [↓reduceIte,inf'_insert (insert_nonempty ..)]
        rw [inf_eq_right.mpr ((inf'_le x (mem_insert_self ..)).trans hx.2)]

end Budget
end ComparisonTree
