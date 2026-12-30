/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.GateCuts

/-! # Counting paths within a gate -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open scoped Classical

/-- A level whose proper nonempty cuts have a common value cannot split
if the sum of its endpoint values differs from twice that value. -/
theorem jump_collapse {f : (Fin d → ℝ) → ℝ} {r w : Fin d → ℝ} {q : Fin d → Fin d}
    (hr : Refines q r) (hw : ∀ U : Finset (Fin d),
      (∀ i j, r i < r j → i ∈ U → j ∈ U) →
      (∀ i j, q i = q j → i ∈ U → j ∈ U) → cube f U = ∑ i ∈ U, w i)
    (c : ℝ) {C W : Finset (Fin d)} (hc : ∀ i, i ∈ C ↔ r i = c)
    (hu : ∀ i, i ∈ W ↔ c < r i)
    (hz : cube f (W ∪ C) + cube f W ≠ 0)
    (hmid : ∀ U : Finset (Fin d), U ⊂ C → U.Nonempty → cube f (W ∪ U) = 0) :
    ∀ i ∈ C, ∀ j ∈ C, q i = q j := by
  have aux (U : Finset (Fin d)) (sub : U ⊆ C)
      (he : ∀ i j, q i = q j → i ∈ U → j ∈ U) :
      cube f (W ∪ U) = (∑ i ∈ W, w i) + ∑ i ∈ U,w i := by
    have dis : Disjoint W U := disjoint_left.mpr fun i hi h =>
      ((hu i).mp hi).ne ((hc i).mp (sub h)).symm
    rw [hw,sum_union dis]
    · intro i j e hi
      apply mem_union_left
      apply (hu j).mpr
      rcases mem_union.mp hi with h|h
      · exact ((hu i).mp h).trans e
      · exact ((hc i).mp (sub h)).symm.trans_lt e
    · intro i j e hi
      exact mem_union.mpr ((mem_union.mp hi).imp
        (fun h => (hu j).mpr (((hu i).mp h).trans_eq (hr i j e))) (he _ _ e))
  intro i hi j hj
  by_contra ne
  let U := C.filter fun k => q k = q i
  let V := C.filter fun k => ¬q k = q i
  have hU : U ⊂ C := ⟨filter_subset ..,fun e => ne (mem_filter.mp (e hj)).2.symm⟩
  have hV : V ⊂ C := ⟨filter_subset ..,fun e => (mem_filter.mp (e hi)).2 rfl⟩
  have hC : ∀ a b, q a = q b → a ∈ C → b ∈ C := by
    intro a b e; rw [hc,hc,hr a b e]; exact id
  have a := hmid U hU ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have b := hmid V hV ⟨j,mem_filter.mpr ⟨hj,Ne.symm ne⟩⟩
  rw [aux U hU.1 (by
    intro x y e h
    exact mem_filter.mpr ⟨hC _ _ e (mem_filter.mp h).1,e.symm.trans (mem_filter.mp h).2⟩)] at a
  rw [aux V hV.1 (by
    intro x y e h
    exact mem_filter.mpr ⟨hC _ _ e (mem_filter.mp h).1,fun t => (mem_filter.mp h).2 (e.trans t)⟩)] at b
  have z := aux ∅ (empty_subset _) (by simp)
  simp only [union_empty,sum_empty,add_zero] at z
  have u : (∑ i ∈ U,w i) + ∑ i ∈ V,w i = ∑ i ∈ C,w i := sum_filter_add_sum_filter_not ..
  apply hz
  rw [aux C (Subset.refl _) hC,z]
  linarith

theorem collapsed_two {A B : Finset (Fin d)} {q : Fin d → Fin d} (hd : Disjoint A B)
    (ha : ∀ i ∈ A, ∀ j ∈ A, q i = q j) (hb : ∀ i ∈ B, ∀ j ∈ B, q i = q j) :
    A.card + B.card - 2 ≤ d - countBlocks q := by
  have small (U : Finset (Fin d)) (h : ∀ i ∈ U, ∀ j ∈ U, q i = q j) : (U.image q).card ≤ 1 := by
    apply card_le_one.mpr
    intro a a' b b'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp b'
    exact h i hi j hj
  have e : univ.image q = (A.image q ∪ B.image q) ∪ (A ∪ B)ᶜ.image q := by
    rw [← image_union,← image_union,union_compl]
  have h := (card_union_le (A.image q ∪ B.image q) ((A ∪ B)ᶜ.image q)).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (small A ha) (small B hb))) card_image_le)
  rw [← e,card_compl,card_union_of_disjoint hd,Fintype.card_fin] at h
  have le := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hd,Fintype.card_fin] at le
  unfold countBlocks
  omega

variable {N t : ℕ} {A B Y : Fin N → Finset (Fin d)}

theorem gate_cost {T : CTree d} (hc : Continuous T.eval)
    (hg : DisjointGates t A B Y) (hf : T.eval = gated t A B Y hg)
    (a : Fin N) {P : Finset (Fin d)} (hp : P ⊆ Y a) {y : Fin d} (hy : y ∈ P) :
    2^((A a).card + (B a).card - 2) ≤ (slice T (gateLevel t (A a) (B a) P y)).card := by
  let r := gateLevel t (A a) (B a) P y
  obtain ⟨q,_,hr,hq,w,hw⟩ := slice_certificate hc (r := r) (p := id)
    (fun _ _ e => congrArg r e)
  rw [count_id] at hq
  apply le_trans _ hq
  apply Nat.pow_le_pow_right (by decide)
  have dis := (hg.1 a).2.2.1
  have priv := (hub_private hg a).mono_right hp
  have cut (U V : Finset (Fin d)) (hu : U ⊆ hubs d t) (hv : V ⊆ Y a) :
      cube T.eval (U ∪ V) =
        if A a ⊆ U ∧ Disjoint (B a) U then (V.card : ℝ) else 0 := by
    rw [hf]
    change gated _ _ _ _ hg (bit (U ∪ V)) - gated _ _ _ _ hg 0 = _
    rw [gate_zero hg,sub_zero,gate_cut hg a hv hu]
  have levels (i) :
      (i ∈ A a ↔ r i = 4) ∧ (i ∈ ({y} : Finset _) ↔ 4 < r i) ∧
      (i ∈ B a ↔ r i = 2) ∧ (i ∈ A a ∪ P ↔ 2 < r i) := by
    have ha := @hubA _ _ _ _ _ _ hg a i
    have hb := @hubB _ _ _ _ _ _ hg a i
    have hn : i ∈ P → i ∉ hubs d t := fun h => disjoint_right.mp priv h
    have he : i = y → i ∈ P := by grind
    have hd : i ∈ A a → i ∉ B a := fun h => disjoint_left.mp dis h
    unfold r gateLevel
    split_ifs <;> norm_num <;> grind
  apply collapsed_two dis
  · have sing : ({y} : Finset _) ⊆ Y a := singleton_subset_iff.mpr (hp hy)
    refine jump_collapse hr hw 4 (fun i => (levels i).1) (fun i => (levels i).2.1) ?_ ?_
    · have sub : ¬ A a ⊆ ∅ := fun e => (hg.1 a).1.ne_empty (subset_empty.mp e)
      have zero := cut ∅ {y} (empty_subset _) sing
      simp [sub] at zero
      rw [union_comm,cut _ _ (hubA hg a) sing,zero,if_pos ⟨Subset.refl _,dis.symm⟩]
      norm_num
    · intro U h _
      rw [union_comm,cut _ _ (h.1.trans (hubA hg a)) sing,if_neg (fun e => h.2 e.1)]
  · refine jump_collapse hr hw 2 (fun i => (levels i).2.2.1) (fun i => (levels i).2.2.2) ?_ ?_
    · have aux (U : Finset (Fin d)) (hu : U ⊆ B a) (hn : U.Nonempty) :
          cube T.eval (A a ∪ P ∪ U) = 0 := by
        have sub := union_subset (hubA hg a) (hu.trans (hubB hg a))
        rw [union_right_comm,cut _ _ sub hp,if_neg]
        obtain ⟨j,hj⟩ := hn
        exact fun h => disjoint_left.mp h.2 (hu hj) (mem_union_right _ hj)
      rw [aux _ (Subset.refl _) (hg.1 a).2.1,cut _ _ (hubA hg a) hp,
        if_pos ⟨Subset.refl _,dis.symm⟩,zero_add]
      exact_mod_cast (card_pos.mpr (show P.Nonempty from ⟨y,hy⟩)).ne'
    · intro U h hn
      rw [union_right_comm,cut _ _ (union_subset (hubA hg a) (h.1.trans (hubB hg a))) hp,if_neg]
      obtain ⟨j,hj⟩ := hn
      exact fun e => disjoint_left.mp e.2 (h.1 hj) (mem_union_right _ hj)

end ComparisonTree
