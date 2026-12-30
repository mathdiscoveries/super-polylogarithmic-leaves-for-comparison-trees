/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Convex

/-! # Forced comparisons and the linear lower bound -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Both orientations count as tests of the same pair. -/
def tested (T : CTree d) (a b : Fin d) : Prop :=
  match T with
  | .leaf _ _ => False
  | .node i j _ l r => (a = i ∧ b = j) ∨ (a = j ∧ b = i) ∨ tested l a b ∨ tested r a b

theorem trace_tests (T : CTree d) (x y : Fin d → ℝ)
    (h : ∀ i j, tested T i j → (x i < x j ↔ y i < y j)) : trace T x = trace T y := by
  induction T with
  | leaf => rfl
  | node i j he l r hl hr =>
    simp only [trace,h i j (Or.inl ⟨rfl,rfl⟩),
      hl (fun _ _ a => h _ _ (Or.inr (Or.inr (Or.inl a)))),
      hr (fun _ _ a => h _ _ (Or.inr (Or.inr (Or.inr a))))]

theorem tested_symm (T : CTree d) (i j) (h : tested T i j) : tested T j i := by
  induction T with
  | leaf => contradiction
  | node => simp only [tested] at *; tauto

/-- Reverse two adjacent entries in an order with prescribed upper set. -/
theorem forced_test {T : CTree d} (hc : Continuous T.eval)
    (i j : Fin d) (h : (interactionGraph T.eval).Adj i j) : tested T i j := by
  obtain ⟨hne,S,hi,hj,hk⟩ := adj_iff.mp h
  let x : Fin d → ℝ := fun a => if a ∈ S then 3 else if a = i then 2 else if a = j then 1 else 0
  let y : Fin d → ℝ := fun a => if a ∈ S then 3 else if a = i then 1 else if a = j then 2 else 0
  by_contra hn
  have e : trace T x = trace T y := by
    apply trace_tests
    intro a b hab
    have h1 : ¬(a = i ∧ b = j) := by rintro ⟨rfl,rfl⟩; contradiction
    have h2 : ¬(a = j ∧ b = i) := by rintro ⟨rfl,rfl⟩; exact hn (tested_symm _ _ _ hab)
    unfold x y
    split_ifs <;> first | norm_num; done | tauto
  have a : (label T x).1 i = marginal T.eval i S := by
    apply label_marginal hc
    · intro k
      simp [x,hi]
      split_ifs <;> norm_num <;> tauto
    · intro k
      simp [x,hi]
      split_ifs <;> norm_num ; tauto
  have b : (label T y).1 i = marginal T.eval i (insert j S) := by
    apply label_marginal hc
    · intro k
      simp [y,hi]
      split_ifs <;> norm_num <;> grind
    · intro k
      simp [y,hi]
      split_ifs <;> norm_num <;> grind
  rw [label_eq e,b] at a
  unfold marginal at a
  apply hk
  unfold kink
  linarith

theorem contract_tests (T : CTree d) (p : Fin d → Fin d) :
    ∃ q : Fin d → Fin d, Refines p q ∧ countBlocks p + 1 ≤ countBlocks q + T.leaves ∧
    ∀ i j, tested T i j → q i = q j := by
  induction T generalizing p with
  | leaf => exact ⟨p,fun _ _ => id,le_rfl,fun _ _ h => False.elim h⟩
  | node i j h l r hl hr =>
    have step : ∃ a : Fin d → Fin d, Refines p a ∧ countBlocks p ≤ countBlocks a + 1 ∧
        a i = a j := by
      by_cases e : p i = p j
      · exact ⟨p,fun _ _ => id,by omega,e⟩
      · let a := fun k => if p k = p i then p j else p k
        refine ⟨a,fun u v he => by simp [a,he],?_,by simp [a]⟩
        have sub : univ.image p ⊆ insert (p i) (univ.image a) := by
          intro u hu
          obtain ⟨v,_,rfl⟩ := mem_image.mp hu
          by_cases hv : p v = p i
          · simp [hv]
          · exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_univ _,ite_eq_right hv⟩)
        exact (card_le_card sub).trans (card_insert_le ..)
    obtain ⟨a,ha,ca,hij⟩ := step
    obtain ⟨b,hb,cb,hbl⟩ := hl a
    obtain ⟨q,hq,cq,hqr⟩ := hr b
    refine ⟨q,fun u v e => hq u v (hb u v (ha u v e)),by rw [CTree.leaves]; omega,?_⟩
    intro u v e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|e|e
    · exact hq _ _ (hb _ _ hij)
    · exact hq _ _ (hb _ _ hij.symm)
    · exact hq u v (hbl _ _ e)
    · exact hqr _ _ e

theorem linear_bound (hd : 2 ≤ d) (T : CTree d) (hc : Continuous T.eval)
    (hn : ¬ Separable T.eval) : d ≤ T.leaves := by
  obtain ⟨q,_,h,he⟩ := contract_tests T id
  obtain ⟨b,hb,hu⟩ := count_surj q
  have hq := card_of_edges (interactionGraph T.eval) b hb
    (fun i j e => hu _ _ (he _ _ (forced_test hc i j e)))
  rw [← (components_blocks d hd T hc).1,(nonseparable_iff_one_block d hd _).mp hn] at hq
  rw [count_id] at h
  omega

end ComparisonTree
