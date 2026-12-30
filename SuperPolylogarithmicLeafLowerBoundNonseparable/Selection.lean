/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Selector

/-! # Order properties of the selector on five coordinates -/

@[expose] public noncomputable section
namespace ComparisonTree
namespace Five
open Finset Plan

/-- Pointwise certificate including the cases of equal coordinates. -/
def Good (x : Fin 5 → ℝ) (o : Result) : Prop :=
  o.pair.card = 2 ∧ o.v ∉ o.pair ∧ x o.v ≤ x o.u ∧
    (∀ i ∈ o.pair, x o.u ≤ x i) ∧ (∀ i ∉ o.pair, x i ≤ x o.v)

def Covers (a b c e z : Fin 5) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ a ≠ z ∧ b ≠ c ∧ b ≠ e ∧ b ≠ z ∧ c ≠ e ∧ c ≠ z ∧ e ≠ z ∧
  ∀ i, i = a ∨ i = b ∨ i = c ∨ i = e ∨ i = z

set_option maxHeartbeats 1000000 in
theorem finish_good (x : Fin 5 → ℝ) (a b c e z : Fin 5) (cov : Covers a b c e z)
    (h : x a ≤ x b) (k : x b ≤ x e) (l : x c ≤ x e) :
    Good x (run x (finish a b c e z)) := by

  obtain ⟨ab,ac,ae,az,bc,be,bz,ce,cz,ez,all⟩ := cov
  have valid (u w v : Fin 5) (huw : u ≠ w) (hvu : v ≠ u) (hvw : v ≠ w)
      (hvu' : x v ≤ x u) (huw' : x u ≤ x w)
      (last : ∀ i, i ≠ u → i ≠ w → x i ≤ x v) : Good x ⟨u,w,v⟩ := by
    refine ⟨?_,?_,hvu',?_,?_⟩
    · simp [Result.pair,huw]
    · simp [Result.pair,hvu,hvw]
    · simp [Result.pair,huw']
    · intro i hi
      simp only [Result.pair,mem_insert,mem_singleton,not_or] at hi
      exact last i hi.1 hi.2
  unfold finish
  rw [run]
  split
  · rename_i hbc
    rw [run]
    split
    · rename_i hzb
      refine valid c e b ce bc be (le_of_lt hbc) l ?_
      intro i hi hj
      rcases all i with rfl|rfl|rfl|rfl|rfl
      · exact h
      · exact le_rfl
      · exact (hi rfl).elim
      · exact (hj rfl).elim
      · exact (le_of_lt hzb)
    · rename_i hzb
      rw [run]
      split
      · rename_i hzc
        refine valid c e z ce (cz).symm (ez).symm (le_of_lt hzc) l ?_
        intro i hi hj
        rcases all i with rfl|rfl|rfl|rfl|rfl
        · exact (h.trans (le_of_not_gt hzb))
        · exact (le_of_not_gt hzb)
        · exact (hi rfl).elim
        · exact (hj rfl).elim
        · exact le_rfl
      · rename_i hzc
        rw [run]
        split
        · rename_i hze
          refine valid z e c (ez).symm cz ce (le_of_not_gt hzc) (le_of_lt hze) ?_
          intro i hi hj
          rcases all i with rfl|rfl|rfl|rfl|rfl
          · exact (h.trans (le_of_lt hbc))
          · exact (le_of_lt hbc)
          · exact le_rfl
          · exact (hj rfl).elim
          · exact (hi rfl).elim
        · rename_i hze
          refine valid e z c ez ce cz l (le_of_not_gt hze) ?_
          intro i hi hj
          rcases all i with rfl|rfl|rfl|rfl|rfl
          · exact (h.trans (le_of_lt hbc))
          · exact (le_of_lt hbc)
          · exact le_rfl
          · exact (hi rfl).elim
          · exact (hj rfl).elim
  · rename_i hbc
    rw [run]
    split
    · rename_i hbz
      rw [run]
      split
      · rename_i hze
        refine valid z e b (ez).symm bz be (le_of_lt hbz) (le_of_lt hze) ?_
        intro i hi hj
        rcases all i with rfl|rfl|rfl|rfl|rfl
        · exact h
        · exact le_rfl
        · exact (le_of_not_gt hbc)
        · exact (hj rfl).elim
        · exact (hi rfl).elim
      · rename_i hze
        refine valid e z b ez be bz k (le_of_not_gt hze) ?_
        intro i hi hj
        rcases all i with rfl|rfl|rfl|rfl|rfl
        · exact h
        · exact le_rfl
        · exact (le_of_not_gt hbc)
        · exact (hi rfl).elim
        · exact (hj rfl).elim
    · rename_i hbz
      rw [run]
      split
      · rename_i haz
        rw [run]
        split
        · rename_i hzc
          refine valid b e c be (bc).symm ce (le_of_not_gt hbc) k ?_
          intro i hi hj
          rcases all i with rfl|rfl|rfl|rfl|rfl
          · exact ((le_of_lt haz).trans (le_of_lt hzc))
          · exact (hi rfl).elim
          · exact le_rfl
          · exact (hj rfl).elim
          · exact (le_of_lt hzc)
        · rename_i hzc
          refine valid b e z be (bz).symm (ez).symm (le_of_not_gt hbz) k ?_
          intro i hi hj
          rcases all i with rfl|rfl|rfl|rfl|rfl
          · exact (le_of_lt haz)
          · exact (hi rfl).elim
          · exact (le_of_not_gt hzc)
          · exact (hj rfl).elim
          · exact le_rfl
      · rename_i haz
        rw [run]
        split
        · rename_i hac
          refine valid b e c be (bc).symm ce (le_of_not_gt hbc) k ?_
          intro i hi hj
          rcases all i with rfl|rfl|rfl|rfl|rfl
          · exact (le_of_lt hac)
          · exact (hi rfl).elim
          · exact le_rfl
          · exact (hj rfl).elim
          · exact ((le_of_not_gt haz).trans (le_of_lt hac))
        · rename_i hac
          refine valid b e a be ab ae h k ?_
          intro i hi hj
          rcases all i with rfl|rfl|rfl|rfl|rfl
          · exact le_rfl
          · exact (hi rfl).elim
          · exact (le_of_not_gt hac)
          · exact (hj rfl).elim
          · exact (le_of_not_gt haz)

theorem good (x : Fin 5 → ℝ) : Good x (run x plan) := by
  unfold plan
  rw [run]
  split <;> unfold second <;> rw [run] <;> split <;> unfold duel <;> rw [run] <;> split
  · rename_i i j l
    exact finish_good x 0 1 2 3 4 (by unfold Covers; decide) (le_of_lt i) l.le (le_of_lt j)
  · rename_i i j l
    exact finish_good x 2 3 0 1 4 (by unfold Covers; decide) (le_of_lt j) (le_of_not_gt l) (le_of_lt i)
  · rename_i i j l
    exact finish_good x 0 1 3 2 4 (by unfold Covers; decide) (le_of_lt i) l.le (le_of_not_gt j)
  · rename_i i j l
    exact finish_good x 3 2 0 1 4 (by unfold Covers; decide) (le_of_not_gt j) (le_of_not_gt l) (le_of_lt i)
  · rename_i i j l
    exact finish_good x 1 0 2 3 4 (by unfold Covers; decide) (le_of_not_gt i) l.le (le_of_lt j)
  · rename_i i j l
    exact finish_good x 2 3 1 0 4 (by unfold Covers; decide) (le_of_lt j) (le_of_not_gt l) (le_of_not_gt i)
  · rename_i i j l
    exact finish_good x 1 0 3 2 4 (by unfold Covers; decide) (le_of_not_gt i) l.le (le_of_not_gt j)
  · rename_i i j l
    exact finish_good x 3 2 1 0 4 (by unfold Covers; decide) (le_of_not_gt j) (le_of_not_gt l) (le_of_not_gt i)

end Five
end ComparisonTree
