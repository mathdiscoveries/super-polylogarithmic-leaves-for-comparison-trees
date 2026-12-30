/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Components
public import Mathlib.Data.Fintype.BigOperators

/-! # Private coordinates indexed by distinct words of top pairs -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Coordinates are either private or positions in disjoint blocks of five.
Each private coordinate has its own word of two-element subsets. -/
structure Layout (d g r : ℕ) where
  addr : Fin r ⊕ (Fin g × Fin 5) ≃ Fin d
  top : Fin r → Fin g → Finset (Fin 5)
  size : ∀ y m, (top y m).card = 2
  inj : Function.Injective top

namespace Layout

variable {g r : ℕ}

theorem exists_layout (hd : d = 5*g+r) (hr : r ≤ 10^g) : Nonempty (Layout d g r) := by
  let U := (univ : Finset (Fin 5)).powersetCard 2
  have c : Fintype.card (Fin g → ↥U) = 10^g := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    have h : U.card = 10 := by unfold U; rw [card_powersetCard,card_univ,Fintype.card_fin]; decide
    rw [h]
  let f := (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card (Fin g → ↥U) by rw [c,Fintype.card_fin]; exact hr)).some
  refine ⟨⟨Fintype.equivOfCardEq (by simp [hd,Nat.mul_comm,Nat.add_comm]),fun y m => (f y m).val,?_,?_⟩⟩
  · intro y m; exact (mem_powersetCard.mp (f y m).property).2
  · intro y z e; exact f.injective (funext fun m => Subtype.ext (congrFun e m))

variable (L : Layout d g r)

def priv (y : Fin r) := L.addr (.inl y)
def hub (m : Fin g) (i : Fin 5) := L.addr (.inr (m,i))

theorem winners (y : Fin r) (m : Fin g) : (L.top y m).Nonempty :=
  card_pos.mp (by rw [L.size]; decide)

theorem losers (y : Fin r) (m : Fin g) : (L.top y m)ᶜ.Nonempty :=
  card_pos.mp (by rw [card_compl,L.size,Fintype.card_fin]; decide)

def high (y : Fin r) (m : Fin g) (x : Fin d → ℝ) :=
  (L.top y m).inf' (L.winners y m) (x ∘ L.hub m)

def low (y : Fin r) (m : Fin g) (x : Fin d → ℝ) :=
  (L.top y m)ᶜ.sup' (L.losers y m) (x ∘ L.hub m)

variable [NeZero g]

def upper (y : Fin r) (x : Fin d → ℝ) :=
  univ.inf' univ_nonempty (fun m => L.high y m x)
def lower (y : Fin r) (x : Fin d → ℝ) :=
  univ.sup' univ_nonempty (fun m => L.low y m x)

/-- A summand is positive only when every requested winner beats every loser. -/
def term (y : Fin r) (x : Fin d → ℝ) :=
  max 0 (min (x (L.priv y)) (L.upper y x) - L.lower y x)

def total (x : Fin d → ℝ) := ∑ y, L.term y x

theorem continuous_total : Continuous L.total := by
  refine continuous_finsetSum _ fun y _ => ?_
  unfold term upper lower high low
  refine continuous_const.max (((continuous_apply _).min ?_).sub ?_)
  · refine Continuous.finset_inf'_apply _ fun m _ => ?_
    exact Continuous.finset_inf'_apply _ fun i _ => continuous_apply _
  · refine Continuous.finset_sup'_apply _ fun m _ => ?_
    exact Continuous.finset_sup'_apply _ fun i _ => continuous_apply _

theorem upper_le (y : Fin r) (x : Fin d → ℝ) (m : Fin g) {i : Fin 5} (h : i ∈ L.top y m) :
    L.upper y x ≤ x (L.hub m i) :=
  (inf'_le (fun k => L.high y k x) (mem_univ m)).trans (inf'_le (x ∘ L.hub m) h)

theorem le_lower (y : Fin r) (x : Fin d → ℝ) (m : Fin g) {i : Fin 5} (h : i ∉ L.top y m) :
    x (L.hub m i) ≤ L.lower y x :=
  (le_sup' (x ∘ L.hub m) (mem_compl.mpr h)).trans (le_sup' (fun k => L.low y k x) (mem_univ m))

/-- Correctly setting the winning positions and setting at most one
private coordinate isolates a single summand on the cube. -/
theorem total_bit (y : Fin r) (S : Finset (Fin d))
    (hp : ∀ z, L.priv z ∈ S → z = y) :
    L.total (bit S) = if L.priv y ∈ S ∧
      (∀ m i, L.hub m i ∈ S ↔ i ∈ L.top y m) then 1 else 0 := by
  classical
  have hn (z) : 0 ≤ L.lower z (bit S) := by
    obtain ⟨i,hi⟩ := L.losers z 0
    exact le_trans (by unfold bit; split <;> norm_num) (L.le_lower z _ 0 (mem_compl.mp hi))
  have zero (z) (h : L.priv z ∉ S) : L.term z (bit S) = 0 := by
    apply max_eq_left
    exact sub_nonpos.mpr ((min_le_left ..).trans (by simpa [bit,h] using hn z))
  unfold total
  rw [sum_eq_single y (fun z _ ne => zero z (mt (hp z) ne)) (by simp)]
  split
  · next h =>
    have u : 1 ≤ L.upper y (bit S) := by
      refine le_inf' _ _ fun m _ => le_inf' _ _ fun i hi => ?_
      simp [bit,(h.2 m i).mpr hi]
    have l : L.lower y (bit S) ≤ 0 := by
      refine sup'_le _ _ fun m _ => sup'_le _ _ fun i hi => ?_
      simp [bit,mt (h.2 m i).mp (mem_compl.mp hi)]
    rw [term,show bit S (L.priv y) = 1 by simp [bit,h.1],min_eq_left u,le_antisymm l (hn y)]
    norm_num
  · next h =>
    by_cases hy : L.priv y ∈ S
    · apply max_eq_left
      apply sub_nonpos.mpr
      by_contra! e
      apply h
      refine ⟨hy,fun m i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
      · by_contra he
        have t := (L.le_lower y (bit S) m he).trans_lt (e.trans_le (min_le_left ..))
        simp [bit,hi,hy] at t
      · by_contra he
        have t := (hn y).trans_lt (e.trans_le ((min_le_right ..).trans (L.upper_le y _ m hi)))
        simp [bit,he] at t
    · exact zero y hy

theorem complete_edges (y : Fin r) (m : Fin g) (i : Fin 5) :
    (interactionGraph L.total).Adj (L.priv y) (L.hub m i) := by
  classical
  let U := univ.filter fun j => ∃ n k, k ∈ L.top y n ∧ L.hub n k = j
  have hu (n k) : L.hub n k ∈ U ↔ k ∈ L.top y n := by
    simp only [U,mem_filter,mem_univ,true_and]; simp [U,hub,Prod.mk.injEq]
  have hp (z) : L.priv z ∉ U := by simp only [U,mem_filter,mem_univ,true_and]; simp [U,hub,priv]
  let j := L.hub m i
  let S := U.erase j
  have ne (z) (n) (k) : L.priv z ≠ L.hub n k := by simp [priv,hub]
  have v (A : Finset (Fin d)) (h : ∀ z, L.priv z ∉ A) :
      L.total (bit (insert (L.priv y) A)) - L.total (bit A) =
        if (∀ n k, L.hub n k ∈ A ↔ k ∈ L.top y n) then 1 else 0 := by
    rw [L.total_bit y _ (by intro z hz; rcases mem_insert.mp hz with e|e; simpa [priv] using e; exact (h z e).elim),L.total_bit y _ (by simp [h])]
    simp [h,fun n k => (ne y n k).symm]
  have hs (z) : L.priv z ∉ S := by simp [S,hp]
  have hi (z) : L.priv z ∉ insert j S := by simp [j,hs,ne]
  apply adj_iff.mpr
  refine ⟨ne _ _ _,S,hs _,notMem_erase _ _,?_⟩
  have a := v S hs
  have b := v (insert j S) hi
  unfold kink cube
  change L.total (bit (insert (L.priv y) S)) - L.total 0 +
    (L.total (bit (insert j S)) - L.total 0) - (L.total (bit S) - L.total 0) -
    (L.total (bit (insert (L.priv y) (insert j S))) - L.total 0) ≠ 0
  by_cases e : i ∈ L.top y m
  · rw [if_neg (fun u => notMem_erase j U ((u m i).mpr e))] at a
    have eq : insert j S = U := insert_erase ((hu m i).mpr e)
    rw [if_pos (by rw [eq]; exact hu)] at b
    linarith
  · have eq : S = U := erase_eq_of_notMem (mt (hu m i).mp e)
    rw [if_pos (by rw [eq]; exact hu)] at a
    rw [if_neg (fun u => e ((u m i).mp (mem_insert_self ..)))] at b
    linarith

theorem nonsep [NeZero r] : ¬ Separable L.total := by
  intro h
  obtain ⟨_,_,b,hb,f,he⟩ := sep_two h
  have edge (y m i) := edges_of_sum b f he _ _ (L.complete_edges y m i)
  have constant (j) : b j = b (L.priv 0) := by
    obtain ⟨z,rfl⟩ := L.addr.surjective j
    rcases z with y|⟨m,i⟩
    · exact (edge y 0 0).trans (edge 0 0 0).symm
    · exact (edge 0 m i).symm
  obtain ⟨i,hi⟩ := hb 0
  obtain ⟨j,hj⟩ := hb 1
  exact (by decide : (0 : Fin 2) ≠ 1) (hi.symm.trans ((constant i).trans ((constant j).symm.trans hj)))

end Layout
end ComparisonTree
