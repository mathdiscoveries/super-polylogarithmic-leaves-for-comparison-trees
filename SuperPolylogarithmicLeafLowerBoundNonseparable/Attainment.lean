/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Convex
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Variation

/-! # Exact minima and examples in both curvature classes -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Theorem 2(1). Both classes attain the bound at every possible block count. -/
theorem component_attainment (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    (∃ T : CTree d, Continuous T.eval ∧ ConvexOn ℝ Set.univ T.eval ∧
      blockCount T.eval = c ∧ T.leaves = 2 ^ (d - c)) ∧
    (∃ T : CTree d, Continuous T.eval ∧ ConcaveOn ℝ Set.univ T.eval ∧
      blockCount T.eval = c ∧ T.leaves = 2 ^ (d - c)) := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d)))
    (show d - c + 1 ≤ _ by simp; omega)
  have h : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨T,hT,hL⟩ := maximum_tree S h
  obtain ⟨ht,hv⟩ := maximum_properties S h
  rw [← hT] at ht hv
  have hu := maximum_blocks_le S h
  rw [← hT,hS] at hu
  rw [hS,Nat.add_sub_cancel] at hL
  have hn := (component_bound d hd T ht (.inl hv)).2
  rw [hL,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hn
  have hb : blockCount T.eval = c := by omega
  obtain ⟨U,hU,he⟩ := negate_tree T
  refine ⟨⟨T,ht,hv,hb,hL⟩,U,?_⟩
  rw [hU,blocks_neg,he]
  exact ⟨ht.neg,hv.neg,hb,hL⟩

theorem minimum_of_attainment (d : ℕ) (hd : 2 ≤ d) (P : ((Fin d → ℝ) → ℝ) → Prop)
    (hp : ∀ f, P f → ConvexOn ℝ Set.univ f ∨ ConcaveOn ℝ Set.univ f)
    (ha : ∃ T : CTree d, Continuous T.eval ∧ P T.eval ∧
      blockCount T.eval = 1 ∧ T.leaves = 2 ^ (d - 1)) :
    leastLeaves d P = 2 ^ (d - 1) := by
  unfold leastLeaves
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨T,ht,hv,hb,he⟩ := ha
    exact ⟨T,ht,(nonseparable_iff_one_block d hd _).mpr hb,hv,he⟩
  · rintro n ⟨T,ht,hn,hv,rfl⟩
    simpa only [(nonseparable_iff_one_block d hd _).mp hn] using
      (component_bound d hd T ht (hp _ hv)).2

/-- Theorem 2(2). Exact separate minima for nonseparable convex and
nonseparable concave continuous trees. -/
theorem convex_concave_minima (d : ℕ) (hd : 2 ≤ d) :
    leastLeaves d (ConvexOn ℝ Set.univ) = 2 ^ (d - 1) ∧
    leastLeaves d (ConcaveOn ℝ Set.univ) = 2 ^ (d - 1) := by
  obtain ⟨a,b⟩ := component_attainment d hd 1 le_rfl (by omega)
  exact ⟨minimum_of_attainment d hd _ (fun _ => Or.inl) a,
    minimum_of_attainment d hd _ (fun _ => Or.inr) b⟩

theorem max_full (hd : 2 ≤ d) :
    ∃ T : CTree d, T.eval = (fun x => sSup (Set.range x)) ∧ Continuous T.eval ∧
      ¬ Separable T.eval ∧ ConvexOn ℝ Set.univ T.eval ∧ T.leaves = 2 ^ (d - 1) := by
  have h : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨T,hT,hL⟩ := maximum_tree univ h
  obtain ⟨ht,hv⟩ := maximum_properties univ h
  have hu := maximum_blocks_le univ h
  rw [← hT] at ht hv hu
  simp only [card_univ,Fintype.card_fin,Nat.sub_self,zero_add] at hu hL
  refine ⟨T,?_,ht,?_,hv,hL⟩
  · rw [hT]
    funext x
    apply le_antisymm
    · apply sup'_le
      intro i _
      exact le_csSup (Set.finite_range x).bddAbove (Set.mem_range_self i)
    · apply csSup_le ⟨_,Set.mem_range_self (⟨0,by omega⟩ : Fin d)⟩
      rintro _ ⟨i,rfl⟩
      exact le_sup' x (mem_univ i)
  · intro he
    have hu' : 2 ≤ blockCount T.eval := le_csSup (sizes_bdd _) (sep_two he)
    omega

/-- Theorem 2(2). The maximum and the sum of absolute adjacent differences
each attain the convex minimum. Their negatives attain the concave minimum. -/
theorem extremizers (d : ℕ) (hd : 2 ≤ d) (f : (Fin d → ℝ) → ℝ)
    (hf : f = (fun x => sSup (Set.range x)) ∨ f = pathVariation) :
    (∃ T : CTree d, T.eval = f ∧ Continuous T.eval ∧ ¬ Separable T.eval ∧
      ConvexOn ℝ Set.univ T.eval ∧ T.leaves = 2 ^ (d - 1)) ∧
    (∃ T : CTree d, T.eval = -f ∧ Continuous T.eval ∧ ¬ Separable T.eval ∧
      ConcaveOn ℝ Set.univ T.eval ∧ T.leaves = 2 ^ (d - 1)) := by
  suffices H : ∃ T : CTree d, T.eval = f ∧ Continuous T.eval ∧ ¬ Separable T.eval ∧
      ConvexOn ℝ Set.univ T.eval ∧ T.leaves = 2 ^ (d - 1) by
    obtain ⟨T,hT,ht,hn,hv,hL⟩ := H
    obtain ⟨U,hU,he⟩ := negate_tree T
    refine ⟨⟨T,hT,ht,hn,hv,hL⟩,U,?_⟩
    rw [hU,he]
    refine ⟨by rw [hT],ht.neg,?_,hv.neg,hL⟩
    rw [nonseparable_iff_one_block d hd,blocks_neg]
    exact (nonseparable_iff_one_block d hd _).mp hn
  rcases hf with rfl|rfl
  · exact max_full hd
  · obtain ⟨T,hT,hL⟩ := variation_tree hd
    refine ⟨T,hT,?_⟩
    rw [hT]
    exact ⟨(variation_properties d).1,variation_nonsep d,(variation_properties d).2,hL⟩

end ComparisonTree
