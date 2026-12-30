/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Chambers
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Blocks

/-! # Local slopes and interaction components -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

variable {f : (Fin d → ℝ) → ℝ} {T : CTree d}

theorem adj_iff {i j : Fin d} : (interactionGraph f).Adj i j ↔
    i ≠ j ∧ ∃ S, i ∉ S ∧ j ∉ S ∧ kink f i j S ≠ 0 := by
  rw [interactionGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_,Or.inl⟩
  rintro (h|⟨S,hj,hi,h⟩)
  · exact h
  · exact ⟨S,hi,hj,by simpa only [kink,insert_comm j i,add_comm] using h⟩

theorem marginal_local (i : Fin d) (A S : Finset (Fin d))
    (ha : ∀ j, (interactionGraph f).Adj i j → j ∈ A) (hi : i ∉ S) :
    marginal f i S = marginal f i (S ∩ A) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S ⊆ A
    · rw [inter_eq_left.mpr h]
    obtain ⟨j,hj,hja⟩ := not_subset.mp h
    have hij : i ≠ j := by rintro rfl; contradiction
    have e : kink f i j (S.erase j) = 0 := by
      by_contra hn
      exact hja (ha j (adj_iff.mpr ⟨hij,_,notMem_mono (erase_subset _ _) hi,
        notMem_erase _ _,hn⟩))
    have eq : S ∩ A = S.erase j ∩ A := by
      ext k
      by_cases hk : k = j <;> simp [hk,hja]
    rw [eq,← ih _ (erase_ssubset hj) (notMem_mono (erase_subset _ _) hi)]
    unfold marginal
    rw [kink,insert_erase hj] at e
    linarith

/-- The strict upper set after breaking ties by coordinate index. -/
def above (x : Fin d → ℝ) (i : Fin d) :=
  univ.filter fun j => x i < x j ∨ x i = x j ∧ i < j

theorem representation (hc : Continuous T.eval) (x : Fin d → ℝ) :
    T.eval x = (∑ i, marginal T.eval i (above x i) * x i) + T.eval 0 := by
  obtain ⟨t,ht⟩ := (refine_order x (fun i => (i.val : ℝ))).exists
  let y := fun i => x i + t * (i.val : ℝ)
  have ho (i j) : y i < y j ↔ x i < x j ∨ x i = x j ∧ i < j := by
    simpa only [y,Nat.cast_lt,Fin.lt_def] using ht i j
  have hu (i j) (he : y j = y i) : j = i := by
    have a := mt (ho i j).mpr (by simp [he])
    have b := mt (ho j i).mpr (by simp [he])
    have h := le_antisymm (le_of_not_gt (fun e => b (.inl e)))
      (le_of_not_gt (fun e => a (.inl e)))
    exact le_antisymm (le_of_not_gt (fun e => a (.inr ⟨h,e⟩)))
      (le_of_not_gt (fun e => b (.inr ⟨h.symm,e⟩)))
  have hm (i) := label_marginal hc y i (above x i) (by simp [above,ho]) (hu i)
  rw [eval_weak hc y x (fun i j h => le_of_not_gt fun e =>
    h.not_gt ((ho j i).mpr (.inl e))),eval_weak hc y 0 (by simp)]
  simp [hm]

theorem size_of_edges {c : ℕ} (hd : 1 ≤ d) (hc : Continuous T.eval)
    (b : Fin d → Fin c) (hb : Function.Surjective b)
    (he : ∀ i j, (interactionGraph T.eval).Adj i j → b i = b j) :
    c ∈ sizes T.eval := by
  let r := b ⟨0,hd⟩
  let A (s) := univ.filter fun i => b i = s
  refine size_of_local (Nat.zero_lt_of_lt r.isLt) b hb
    (fun s x => (∑ i ∈ A s, marginal T.eval i (above x i) * x i) +
      if s = r then T.eval 0 else 0) ?_ _ ?_
  · intro s x y h
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    have bi := (mem_filter.mp hi).2
    have ha : ∀ j, (interactionGraph T.eval).Adj i j → j ∈ A s :=
      fun j hj => mem_filter.mpr ⟨mem_univ _, (he i j hj).symm.trans bi⟩
    have eq : above x i ∩ A s = above y i ∩ A s := by
      ext j
      by_cases hj : b j = s
      · simp [above,A,hj,h i bi,h j hj]
      · simp [A,hj]
    rw [marginal_local i _ _ ha (by simp [above]), eq,
        ← marginal_local i _ (above y i) ha (by simp [above]),h i bi]
  · intro x
    unfold A
    rw [sum_add_distrib,sum_fiberwise,representation hc x]
    simp

theorem edges_of_sum {c : ℕ} (b : Fin d → Fin c)
    (g : ∀ r : Fin c, ({i : Fin d // b i = r} → ℝ) → ℝ)
    (he : ∀ x, f x = ∑ r, g r (fun i => x i.val)) :
    ∀ i j, (interactionGraph f).Adj i j → b i = b j := by
  intro i j h
  obtain ⟨_,S,_,_,hk⟩ := adj_iff.mp h
  by_contra hn
  apply hk
  simp only [kink,cube,he,← sum_sub_distrib,← sum_add_distrib]
  apply sum_eq_zero
  intro r _
  have e (k : Fin d) (hkr : b k ≠ r) (U : Finset (Fin d)) :
      (fun a : {a // b a = r} => if a.val ∈ insert k U then (1:ℝ) else 0) =
      (fun a => if a.val ∈ U then 1 else 0) := by
    funext a
    have ne : a.val ≠ k := fun eq => hkr (eq ▸ a.property)
    simp [ne]
  by_cases hr : b i = r
  · have hj := fun h : b j = r => hn (hr.trans h.symm)
    rw [insert_comm i j,e j hj _,e j hj _]
    ring
  · rw [e i hr _, e i hr _]
    ring

theorem card_of_edges {c : ℕ} (G : SimpleGraph (Fin d)) (b : Fin d → Fin c)
    (hb : Function.Surjective b) (he : ∀ i j, G.Adj i j → b i = b j) :
    c ≤ Nat.card G.ConnectedComponent := by
  have hw (i j) (w : G.Walk i j) : b i = b j := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (he _ _ h).trans ih
  let g : G.ConnectedComponent → Fin c := Quot.lift b fun i j h => hw i j h.some
  have hs : Function.Surjective g := by
    intro r
    obtain ⟨i,hi⟩ := hb r
    exact ⟨G.connectedComponentMk i,hi⟩
  simpa using Nat.card_le_card_of_surjective g hs

/-- The interaction components count additive blocks for every continuous
tree. Nonseparability is equivalent to connectedness. -/
theorem components_blocks (d : ℕ) (hd : 2 ≤ d) (T : CTree d)
    (hc : Continuous T.eval) :
    blockCount T.eval = Nat.card (interactionGraph T.eval).ConnectedComponent ∧
    (¬ Separable T.eval ↔ (interactionGraph T.eval).Connected) ∧
    (¬ Separable T.eval ↔ blockCount T.eval = 1) := by
  let G := interactionGraph T.eval
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have eq : blockCount T.eval = Nat.card G.ConnectedComponent := by
    apply IsGreatest.csSup_eq (s := sizes T.eval)
    constructor
    · let e := Finite.equivFin G.ConnectedComponent
      refine size_of_edges (by omega) hc (e ∘ G.connectedComponentMk)
        (e.surjective.comp ?_) (fun i j hij => congrArg e
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hij))
      exact Quot.ind fun i => ⟨i,rfl⟩
    · rintro c ⟨_,_,b,hb,g,he⟩
      exact card_of_edges G b hb (edges_of_sum b g he)
  have hn := nonseparable_iff_one_block d hd T.eval
  refine ⟨eq, hn.trans ?_,hn⟩
  rw [eq,Nat.card_eq_one_iff_unique]
  exact ⟨fun h => ⟨fun _ _ => SimpleGraph.ConnectedComponent.exact (h.1.elim ..)⟩,
    fun h => ⟨h.preconnected.subsingleton_connectedComponent,inferInstance⟩⟩

end ComparisonTree
