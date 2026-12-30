/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Maximum

/-! # Absolute variation along the coordinate path -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

theorem add_tree (T U : CTree d) :
    ∃ V : CTree d, V.eval = (fun x => T.eval x + U.eval x) ∧ V.leaves = T.leaves * U.leaves := by
  induction T with
  | node i j h _ _ hl hr =>
    obtain ⟨L,hL,eL⟩ := hl
    obtain ⟨R,hR,eR⟩ := hr
    refine ⟨.node i j h L R,?_,by simp [CTree.leaves,eL,eR,add_mul]⟩
    funext x
    simp [CTree.eval,hL,hR,ite_add]
  | leaf w b =>
    induction U with
    | node i j h _ _ hl hr =>
      obtain ⟨L,hL,eL⟩ := hl
      obtain ⟨R,hR,eR⟩ := hr
      refine ⟨.node i j h L R,?_,by simp [CTree.leaves,eL,eR]⟩
      funext x
      simp [CTree.eval,hL,hR,add_ite]
    | leaf v c =>
      refine ⟨.leaf (w + v) (b + c),?_,rfl⟩
      funext x
      simp only [CTree.eval,Pi.add_apply,add_mul,sum_add_distrib]
      ring

theorem absolute_tree (i j : Fin d) (h : i ≠ j) :
    ∃ T : CTree d, T.eval = (fun x => |x i - x j|) ∧ T.leaves = 2 := by
  let w := fun a k : Fin d => if k = a then (1:ℝ) else 0
  refine ⟨.node i j h (.leaf (w j - w i) 0) (.leaf (w i - w j) 0),?_,rfl⟩
  funext x
  simp [CTree.eval,w,sub_mul,sum_sub_distrib,ite_mul]
  split
  · next e => rw [abs_of_neg (sub_neg.mpr e)]; ring
  · next e => rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt e))]

/-- Path summand, extended by zero at the last vertex. -/
def variationTerm (i : Fin d) (x : Fin d → ℝ) :=
  if h : i.val + 1 < d then |x i - x ⟨i.val+1,h⟩| else 0

theorem variation_tree (hd : 2 ≤ d) :
    ∃ T : CTree d, T.eval = pathVariation ∧ T.leaves = 2 ^ (d - 1) := by
  let a : Fin d := ⟨d-1,by omega⟩
  have aux (S : Finset (Fin d)) (ha : a ∉ S) :
      ∃ T : CTree d, T.eval = (fun x => ∑ i ∈ S, variationTerm i x) ∧ T.leaves = 2 ^ S.card := by
    induction S using Finset.induction_on with
    | empty => exact ⟨.leaf 0 0,by funext x; simp [CTree.eval],by simp [CTree.leaves]⟩
    | @insert i S hi ih =>
      simp only [mem_insert,not_or] at ha
      have h : i.val + 1 < d := by
        have ne := mt Fin.ext ha.1
        dsimp [a] at ne
        omega
      obtain ⟨T,hT,eT⟩ := ih ha.2
      obtain ⟨U,hU,eU⟩ := absolute_tree i ⟨i.val+1,h⟩ (by simp [Fin.ext_iff])
      obtain ⟨V,hV,eV⟩ := add_tree U T
      refine ⟨V,?_,by rw [eV,eT,eU,card_insert_of_notMem hi,pow_succ',mul_comm 2] <;> ring⟩
      funext x
      rw [hV,hT,hU,sum_insert hi]
      simp [variationTerm,h]
  obtain ⟨T,hT,eT⟩ := aux (univ.erase a) (notMem_erase a univ)
  refine ⟨T,?_,by simpa [card_erase_of_mem (mem_univ a)] using eT⟩
  funext x
  rw [hT]
  change (∑ i ∈ univ.erase a, variationTerm i x) = ∑ i, variationTerm i x
  rw [← sum_erase_add _ _ (mem_univ a)]
  simp [variationTerm,a,show ¬d-1+1 < d by omega]

theorem variation_properties (d : ℕ) :
    Continuous (pathVariation (d := d)) ∧ ConvexOn ℝ Set.univ (pathVariation (d := d)) := by
  constructor
  · apply continuous_finsetSum
    intro i _
    by_cases h : i.val + 1 < d
    · simp only [dite_eq_left h]
      apply Continuous.abs; apply Continuous.sub <;> exact continuous_apply _
    · simp only [dite_eq_right h]
      exact continuous_const
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb _
    simp only [pathVariation,smul_eq_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [add_sub_add_comm,← mul_sub,← mul_sub]
      exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])
    · simp

theorem variation_nonsep (d : ℕ) : ¬ Separable (pathVariation (d := d)) := by
  rintro ⟨A,⟨i,hi⟩,⟨j,hj⟩,g,h,he⟩
  have e : pathVariation (bit A) + pathVariation (bit Aᶜ) =
      pathVariation (fun _ : Fin d => 1) + pathVariation (0 : Fin d → ℝ) := by
    simp only [he]
    have u (k : ↥A) : bit A k.val = 1 := by simp [bit,k.property]
    have v (k : ↥Aᶜ) : bit A k.val = 0 := by simp [bit,mem_compl.mp k.property]
    have w (k : ↥A) : bit Aᶜ k.val = 0 := by simp [bit,k.property]
    have z (k : ↥Aᶜ) : bit Aᶜ k.val = 1 := by simp [bit,k.property]
    simp only [u,v,w,z,Pi.zero_apply]
    ring
  have pos (x : Fin d → ℝ) (k : Fin d) : 0 ≤ variationTerm k x := by
    unfold variationTerm
    split <;> simp
  have nn (x : Fin d → ℝ) : 0 ≤ pathVariation x := sum_nonneg fun k _ => pos x k
  have ez : pathVariation (bit A) = 0 := by
    have hz : pathVariation (0 : Fin d → ℝ) = 0 := by simp [pathVariation]
    have ho : pathVariation (fun _ : Fin d => 1) = 0 := by simp [pathVariation]
    linarith [nn (bit A),nn (bit Aᶜ)]
  have eq (k : Fin d) : variationTerm k (bit A) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => pos (bit A) k)).mp ez k (mem_univ k)
  have all (n : ℕ) (hn : n < d) : bit A ⟨n,hn⟩ = bit A ⟨0,by omega⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have u := eq ⟨n,by omega⟩
      simp only [variationTerm,dite_eq_left hn,abs_eq_zero,sub_eq_zero] at u
      exact u.symm.trans (ih (by omega))
  have h' := (all i.val i.isLt).trans (all j.val j.isLt).symm
  simp [bit,hi,mem_compl.mp hj] at h'

end ComparisonTree
