/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Convex

/-! # Comparison trees for finite maxima and their negatives -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

theorem coord_tree (i : Fin d) :
    ∃ T : CTree d, T.eval = (fun x => x i) ∧ T.leaves = 1 := by
  refine ⟨.leaf (fun j => if j = i then 1 else 0) 0,?_,rfl⟩
  funext x
  simp [CTree.eval,ite_mul]

theorem negate_tree (T : CTree d) : ∃ U : CTree d, U.eval = -T.eval ∧ U.leaves = T.leaves := by
  induction T with
  | leaf w b =>
    refine ⟨.leaf (-w) (-b),?_,rfl⟩
    funext x
    simp [CTree.eval,sum_neg_distrib,add_comm]
  | node i j h l r hl hr =>
    obtain ⟨L,hL,eL⟩ := hl
    obtain ⟨R,hR,eR⟩ := hr
    refine ⟨.node i j h L R,?_,by simp [CTree.leaves,eL,eR]⟩
    funext x
    simp only [CTree.eval,hL,hR,Pi.neg_apply]
    split <;> rfl

theorem sizes_neg {f : (Fin d → ℝ) → ℝ} {c : ℕ} (h : c ∈ sizes f) : c ∈ sizes (-f) := by
  obtain ⟨a,b,p,hp,g,hg⟩ := h
  refine ⟨a,b,p,hp,fun i x => -g i x,fun x => ?_⟩
  simp [hg x,sum_neg_distrib]

theorem blocks_neg (f : (Fin d → ℝ) → ℝ) : blockCount (-f) = blockCount f := by
  apply congrArg sSup (α := Set ℕ)
  ext c
  change c ∈ sizes (-f) ↔ c ∈ sizes f
  exact ⟨fun h => by simpa using sizes_neg h,sizes_neg⟩

/-- Carry a current winner through the unprocessed set. -/
theorem winner_tree (S : Finset (Fin d)) (i : Fin d) (hi : i ∉ S) :
    ∃ T : CTree d, T.eval = (fun x => (insert i S).sup' (insert_nonempty i S) x) ∧
      T.leaves = 2 ^ S.card := by
  induction S using Finset.induction_on generalizing i with
  | empty => simpa using coord_tree i
  | @insert j S hj ih =>
    simp only [mem_insert,not_or] at hi
    obtain ⟨L,hL,eL⟩ := ih j hj
    obtain ⟨R,hR,eR⟩ := ih i hi.2
    refine ⟨.node i j hi.1 L R,?_,?_⟩
    · funext x
      rw [CTree.eval,hL,hR]
      split
      · next h =>
        rw [sup'_insert (insert_nonempty _ _), sup_eq_right.mpr
          (h.le.trans (le_sup' x (mem_insert_self j S)))]
      · next h =>
        simp only [insert_comm i j]
        rw [sup'_insert (insert_nonempty _ _), sup_eq_right.mpr
          ((le_of_not_gt h).trans (le_sup' x (mem_insert_self i S)))]
    · rw [CTree.leaves,eL,eR,card_insert_of_notMem hj,pow_succ,mul_two]

theorem maximum_tree (S : Finset (Fin d)) (hS : S.Nonempty) :
    ∃ T : CTree d, T.eval = (fun x => S.sup' hS x) ∧ T.leaves = 2 ^ (S.card - 1) := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨T,hT,hL⟩ := winner_tree (S.erase i) i (notMem_erase _ _)
  refine ⟨T,?_,by rw [hL,card_erase_of_mem hi]⟩
  simpa [insert_erase hi] using hT

theorem maximum_properties (S : Finset (Fin d)) (hS : S.Nonempty) :
    Continuous (fun x : Fin d → ℝ => S.sup' hS x) ∧
    ConvexOn ℝ Set.univ (fun x : Fin d → ℝ => S.sup' hS x) := by
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert i S _ ih =>
    have h : ConvexOn ℝ Set.univ (fun x : Fin d → ℝ => x i) :=
      ⟨convex_univ,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
    by_cases hs : S.Nonempty
    · simp only [sup'_insert hs]
      exact ⟨(continuous_apply i).max (ih hs).1,h.sup (ih hs).2⟩
    · have hh := not_nonempty_iff_eq_empty.mp hs; subst S
      exact ⟨continuous_apply i,h⟩

theorem maximum_edge (S : Finset (Fin d)) (hS : S.Nonempty)
    (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    (interactionGraph (fun x : Fin d → ℝ => S.sup' hS x)).Adj i j := by
  have val (U : Finset (Fin d)) (k : Fin d) (hk : k ∈ S) (hu : k ∈ U) :
      S.sup' hS (bit U) = 1 := by
    apply le_antisymm
    · exact sup'_le _ _ (fun a _ => by unfold bit; split <;> simp)
    · exact le_sup'_of_le (f := bit U) hk (by simp [bit,hu])
  have zero : S.sup' hS (0 : Fin d → ℝ) = 0 :=
    le_antisymm (sup'_le _ _ (fun _ _ => le_rfl)) (le_sup' (0 : Fin d → ℝ) hi)
  refine adj_iff.mpr ⟨hne,∅,by simp,by simp,?_⟩
  rw [kink,cube_empty]
  change S.sup' hS (bit {i}) - S.sup' hS 0 + (S.sup' hS (bit {j}) - S.sup' hS 0) -
    0 - (S.sup' hS (bit {i,j}) - S.sup' hS 0) ≠ 0
  rw [val _ i hi (by simp),val _ j hj (by simp),val _ i hi (by simp),zero]
  norm_num

/-- Every admissible partition puts the entire maximum set in one fibre. -/
theorem maximum_blocks_le (S : Finset (Fin d)) (hS : S.Nonempty) :
    blockCount (fun x : Fin d → ℝ => S.sup' hS x) ≤ d - S.card + 1 := by
  apply csSup_le (s := sizes (fun x : Fin d → ℝ => S.sup' hS x))
  · obtain ⟨i,_⟩ := hS
    exact ⟨1,one_size (Nat.zero_lt_of_lt i.isLt) _⟩
  rintro c ⟨_,_,b,hb,g,hg⟩
  obtain ⟨i,hi⟩ := hS
  have h : univ ⊆ insert (b i) (Sᶜ.image b) := by
    intro a _
    obtain ⟨j,rfl⟩ := hb a
    by_cases hj : j ∈ S
    · by_cases e : j = i
      · simp [e]
      · exact mem_insert.mpr (.inl (edges_of_sum b g hg _ _ (maximum_edge S ⟨i,hi⟩ j i hj hi e)))
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_compl.mpr hj))
  have le := (card_le_card h).trans ((card_insert_le ..).trans (Nat.add_le_add card_image_le (le_refl 1)))
  simpa [card_compl] using le

end ComparisonTree
