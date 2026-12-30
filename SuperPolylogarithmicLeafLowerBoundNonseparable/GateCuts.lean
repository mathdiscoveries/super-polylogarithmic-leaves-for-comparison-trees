/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.GateValues

/-! # Gate values on indicators and separation of private subsets -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open scoped Classical
variable {N t : ℕ} {A B Y : Fin N → Finset (Fin d)}

theorem gate_zero (hg : DisjointGates t A B Y) : gated t A B Y hg 0 = 0 := by
  apply gate_zeros
  intro a y _
  obtain ⟨j,hj⟩ := (hg.1 a).2.1
  exact ⟨j,hj,.inl le_rfl⟩

theorem gate_cut (hg : DisjointGates t A B Y) (a : Fin N)
    {P U : Finset (Fin d)} (hp : P ⊆ Y a) (hu : U ⊆ hubs d t) :
    gated t A B Y hg (bit (U ∪ P)) =
      if A a ⊆ U ∧ Disjoint (B a) U then (P.card : ℝ) else 0 := by
  have b (i) (hi : i ∈ hubs d t) : bit (U ∪ P) i = bit U i := by
    simp [bit,notMem_mono hp (disjoint_left.mp (hub_private hg a) hi)]
  have p (v) (y) (hy : y ∈ Y v) : bit (U ∪ P) y = bit P y := by
    simp [bit,notMem_mono hu (disjoint_right.mp (hub_private hg v) hy)]
  split
  next h =>
    apply gate_count hg a hp 0
    · intro i hi; rw [b i (hubA hg a hi)]; simp [bit,h.1 hi]
    · intro j hj; rw [b j (hubB hg a hj)]; simp [bit,disjoint_left.mp h.2 hj]
    · intro v y hy; rw [p v y hy]; simp [bit]; split <;> simp_all
  next h =>
    apply gate_zeros
    intro v y hy
    obtain ⟨j,hj⟩ := (hg.1 v).2.1
    by_cases hv : a = v
    · subst v
      by_cases sub : A a ⊆ U
      · obtain ⟨k,hk,hku⟩ := not_disjoint_iff.mp (fun e => h ⟨sub,e⟩)
        refine ⟨k,hk,.inl ?_⟩
        rw [b k (hubB hg a hk)]
        simp [bit,hku]; split <;> norm_num
      · obtain ⟨i,hi,hiu⟩ := not_subset.mp sub
        refine ⟨j,hj,.inr ⟨i,hi,?_⟩⟩
        rw [b i (hubA hg a hi)]
        simp [bit,hiu]; split <;> norm_num
    · refine ⟨j,hj,.inl ?_⟩
      rw [p v y hy]
      simp [bit,notMem_mono hp (disjoint_right.mp (hg.2.2.1 a v hv) hy)]
      split <;> norm_num

theorem gate_pair (hg : DisjointGates t A B Y) (a : Fin N)
    {P R : Finset (Fin d)} (hp : P ⊆ Y a) (hr : Disjoint (hubs d t) R) :
    gated t A B Y hg (bit (A a ∪ P) + bit (hubs d t ∪ R)) = (P ∩ R).card := by
  have b (i) (hi : i ∈ hubs d t) :
      (bit (A a ∪ P) + bit (hubs d t ∪ R)) i = bit (A a) i + 1 := by
    simp [bit,hi,notMem_mono hp (disjoint_left.mp (hub_private hg a) hi)]
  apply gate_count hg a (inter_subset_left.trans hp) 1
  · intro i hi; rw [b i (hubA hg a hi)]; simp [bit,hi]
  · intro j hj; rw [b j (hubB hg a hj)]; simp [bit,disjoint_right.mp (hg.1 a).2.2.1 hj]
  · intro v y hy
    have n := disjoint_right.mp (hub_private hg v) hy
    simp only [Pi.add_apply,bit,mem_union,n,notMem_mono (hubA hg a) n,false_or,mem_inter]
    split_ifs <;> norm_num <;> tauto

/-- Private set P includes the distinguished element y. -/
def gateLevel (t : ℕ) (A B P : Finset (Fin d)) (y : Fin d) (i : Fin d) : ℝ :=
  if i ∈ A then 4 else if i ∈ B then 2 else if i ∈ hubs d t then 1 else
    if i ∈ P then (if i = y then 5 else 3) else 0

theorem gate_disjoint {T : CTree d} (hc : Continuous T.eval)
    (hg : DisjointGates t A B Y) (hf : T.eval = gated t A B Y hg)
    (a b : Fin N) (y z : Fin d) {P R : Finset (Fin d)}
    (hp : P ⊆ Y a) (hr : R ⊆ Y b) (ne : ¬ P ⊆ R) :
    Disjoint (slice T (gateLevel t (A a) (B a) P y))
      (slice T (gateLevel t (A b) (B b) R z)) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hu).2
  obtain ⟨w,hw,eq⟩ := (mem_filter.mp hv).2
  have h1 : ∀ i j, x i ≤ x j → bit (A a ∪ P) i ≤ bit (A a ∪ P) j := by
    intro i j he
    by_cases hi : i ∈ A a ∪ P
    · by_cases hj : j ∈ A a ∪ P
      · simp [bit,hi,hj]
      exfalso
      apply he.not_gt
      apply hx
      have h : 3 ≤ gateLevel t (A a) (B a) P y i := by
        rcases mem_union.mp hi with e|e
        · norm_num [gateLevel,e]
        have n := disjoint_right.mp (hub_private hg a) (hp e)
        simp [gateLevel,n,e,notMem_mono (hubA hg a) n,notMem_mono (hubB hg a) n]
        split <;> norm_num
      simp at hj
      refine lt_of_lt_of_le ?_ h
      simp [gateLevel,hj]; split_ifs <;> norm_num
    · simp [bit,hi]; split <;> norm_num
  have h2 : ∀ i j, w i ≤ w j → bit (hubs d t ∪ R) i ≤ bit (hubs d t ∪ R) j := by
    intro i j he
    by_cases hi : i ∈ hubs d t ∪ R
    · by_cases hj : j ∈ hubs d t ∪ R
      · simp [bit,hi,hj]
      exfalso
      apply he.not_gt
      apply hw
      simp at hi hj
      simp [gateLevel,hj,notMem_mono (hubA hg b) hj.1,notMem_mono (hubB hg b) hj.1]
      split_ifs <;> first | norm_num; done | tauto
    · simp [bit,hi]; split <;> norm_num
  have e := common_add hc eq.symm h1 h2
  rw [hf,gate_pair hg a hp ((hub_private hg b).mono_right hr),gate_zero hg,
    gate_cut hg a hp (hubA hg a),gate_cut hg b hr (Subset.refl _),
    if_pos ⟨Subset.refl _,(hg.1 a).2.2.1.symm⟩,if_neg (by
      obtain ⟨j,hj⟩ := (hg.1 b).2.1
      exact fun h => disjoint_left.mp h.2 hj (hubB hg b hj))] at e
  have hlt := card_lt_card (show P ∩ R ⊂ P from
    ⟨inter_subset_left,fun sub => ne (sub.trans inter_subset_right)⟩)
  exact (Nat.cast_lt.mpr hlt : ((P ∩ R).card : ℝ) < P.card).ne (by simpa using e)

end ComparisonTree
