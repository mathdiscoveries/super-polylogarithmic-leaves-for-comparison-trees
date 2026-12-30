/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Forced

/-! # Independent coordinates of small degree -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open scoped Classical

/-- The coordinates tested against a given coordinate anywhere in the tree. -/
def nbr (T : CTree d) (i : Fin d) : Finset (Fin d) := univ.filter (tested T i)

theorem mem_nbr {T : CTree d} {i j : Fin d} : j ∈ nbr T i ↔ tested T i j := by simp [nbr]

theorem nbr_irrefl (T : CTree d) (i : Fin d) : i ∉ nbr T i := by
  rw [mem_nbr]
  induction T with
  | leaf => simp [tested]
  | node => unfold tested; grind

theorem nbr_count (T : CTree d) : (∑ i, (nbr T i).card) + 2 ≤ 2*T.leaves := by
  induction T with
  | leaf w b =>
    have e (i) : nbr (.leaf w b) i = ∅ := by ext j; rw [mem_nbr]; simp [tested]
    simp [e,CTree.leaves]
  | node a b e l r hl hr =>
    have aux (i : Fin d) : (nbr (.node a b e l r) i).card ≤
        (nbr l i).card + (nbr r i).card + (if i = a then 1 else 0) +
        (if i = b then 1 else 0) := by
      let u := fun i j : Fin d => if i = j then ({if j = a then b else a} : Finset _) else ∅
      have hu (j) : (u i j).card = if i = j then 1 else 0 := by simp [u]; split <;> simp
      have sub : nbr (.node a b e l r) i ⊆ nbr l i ∪ nbr r i ∪ u i a ∪ u i b := by
        intro j
        simp only [mem_nbr,tested,mem_union]
        unfold u
        split_ifs <;> simp <;> grind
      rw [← hu,← hu]
      exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
        ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
    have h := sum_le_sum (s := univ) (fun i _ => aux i)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
    rw [CTree.leaves]
    omega

theorem sparse {T : CTree d} {D : ℝ} (hp : 0 < D)
    (h : (T.leaves : ℝ) < d*D/4) :
    ∃ Y : Finset (Fin d), (d : ℝ) ≤ 2 * (D+1) * Y.card ∧
      ∀ y ∈ Y, ((nbr T y).card : ℝ) ≤ D ∧ Disjoint (nbr T y) Y := by
  let V := univ.filter fun i => ((nbr T i).card : ℝ) ≤ D
  have hd : (d : ℝ) ≤ 2 * V.card := by
    have a : (Vᶜ.card : ℝ) * D ≤ ∑ i, ((nbr T i).card : ℝ) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Vᶜ) (by intros; positivity))
      refine sum_le_sum fun i hi => ?_
      simp [V] at hi
      exact hi.le
    have b := nbr_count T
    have c : (Vᶜ.card : ℝ) + V.card = d := by exact_mod_cast
      (show Vᶜ.card + V.card = d by simp)
    apply le_of_mul_le_mul_right _ hp
    have b' : (∑ i, ((nbr T i).card : ℝ)) + 2 ≤ 2 * T.leaves := by exact_mod_cast b
    nlinarith
  let P := fun Y : Finset (Fin d) => ∀ i ∈ Y, Disjoint (nbr T i) Y
  let C := V.powerset.filter P
  obtain ⟨Y,hy,hmax⟩ := exists_max_image C card ⟨∅,by simp [C,P]⟩
  obtain ⟨hsub,hind⟩ := mem_filter.mp hy
  have sub := mem_powerset.mp hsub
  have deg (i) (hi : i ∈ Y) := (mem_filter.mp (sub hi)).2
  refine ⟨Y,?_,fun i hi => ⟨deg i hi,hind i hi⟩⟩
  have cover : V ⊆ Y.biUnion (fun i => insert i (nbr T i)) := by
    intro i hi
    by_contra he
    simp only [mem_biUnion,mem_insert,not_exists,not_and,not_or] at he
    have hne : i ∉ Y := fun e => (he i e).1 rfl
    have hm := hmax (insert i Y) (by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩
      intro j hj
      apply disjoint_right.mpr
      intro k hk
      rcases mem_insert.mp hj with e1|hjj <;> rcases mem_insert.mp hk with e2|hkk
      · subst j; subst k; exact nbr_irrefl _ _
      · subst j; exact fun e => (he k hkk).2 (mem_nbr.mpr (tested_symm _ _ _ (mem_nbr.mp e)))
      · subst k; exact (he j hjj).2
      · exact disjoint_right.mp (hind j hjj) hkk)
    rw [card_insert_of_notMem hne] at hm
    omega
  have hv : (V.card : ℝ) ≤ ∑ i ∈ Y, ((insert i (nbr T i)).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  have hle : (V.card : ℝ) ≤ ∑ _i ∈ Y, (D + 1) := by
    refine hv.trans (sum_le_sum fun i hi => ?_)
    rw [card_insert_of_notMem (nbr_irrefl _ _)]
    push_cast
    exact add_le_add_left (deg i hi) _
  rw [sum_const,nsmul_eq_mul] at hle
  linarith

end ComparisonTree
