/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Sparse

/-! # Simultaneous changes of slope and weighted subset counts -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open scoped Classical

theorem all_nbr {T : CTree d} (hc : Continuous T.eval) (i j : Fin d)
    (h : (interactionGraph T.eval).Adj i j) : j ∈ nbr T i := mem_nbr.mpr (forced_test hc i j h)

theorem witness_set {T : CTree d} (hd : 2 ≤ d) (hc : Continuous T.eval)
    (hn : ¬ Separable T.eval) (y : Fin d) :
    ∃ S : Finset (Fin d), S ⊆ nbr T y ∧ marginal T.eval y S ≠ marginal T.eval y ∅ ∧
      ∀ U, U ⊂ S → marginal T.eval y U = marginal T.eval y ∅ := by
  haveI : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨j,hj⟩ := ((components_blocks d hd T hc).2.1.mp hn).preconnected.exists_adj_of_nontrivial y
  obtain ⟨hne,S,hy,_,hk⟩ := adj_iff.mp hj
  let C := (nbr T y).powerset.filter fun U => marginal T.eval y U ≠ marginal T.eval y ∅
  have non : C.Nonempty := by
    by_contra e
    have aux (U : Finset (Fin d)) (hU : y ∉ U) : marginal T.eval y U = marginal T.eval y ∅ := by
      rw [marginal_local y _ U (all_nbr hc y) hU]
      by_contra h
      exact e ⟨_,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,h⟩⟩
    have a := aux S hy
    have b := aux (insert j S) (by simp [hne,hy])
    unfold marginal at a b
    apply hk
    unfold kink
    linarith
  obtain ⟨R,hr,hmin⟩ := exists_min_image C card non
  obtain ⟨hR,h⟩ := mem_filter.mp hr
  refine ⟨R,mem_powerset.mp hR,h,?_⟩
  intro U hu
  by_contra he
  exact (card_lt_card hu).not_ge (hmin U
    (mem_filter.mpr ⟨mem_powerset.mpr (hu.1.trans (mem_powerset.mp hR)),he⟩))

/-- An independent set with changed slopes over one fixed upper set yields
a different path for every subset. -/
theorem active_paths {T : CTree d} (hc : Continuous T.eval) {Y X : Finset (Fin d)}
    (hi : ∀ y ∈ Y, Disjoint (nbr T y) Y)
    (ha : ∀ y ∈ Y, marginal T.eval y (X ∩ nbr T y) ≠ marginal T.eval y ∅) :
    2 ^ Y.card ≤ T.leaves := by
  have aux (U : Finset (Fin d)) : ∃ x : Fin d → ℝ, ∀ y ∈ Y,
      ((label T x).1 y ≠ marginal T.eval y ∅ ↔ y ∈ U) := by
    let r := fun i => if i ∈ Y then (if i ∈ U then (1 : ℝ) else 3) else if i ∈ X then 2 else 0
    obtain ⟨t,ht⟩ := (refine_order r (fun i => (i.val : ℝ))).exists
    let x := fun i => r i + t * i.val
    have lt (i j) (e : r i < r j) : x i < x j := (ht i j).mpr (.inl e)
    have inj : Function.Injective x := by
      intro i j e
      have eq : r i = r j := le_antisymm (le_of_not_gt fun a => (lt j i a).ne e.symm)
        (le_of_not_gt fun a => (lt i j a).ne e)
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact False.elim ((ht i j |>.mpr (.inr ⟨eq,by exact_mod_cast h⟩)).ne e)
      · exact h
      · exact False.elim ((ht j i |>.mpr (.inr ⟨eq.symm,by exact_mod_cast h⟩)).ne e.symm)
    refine ⟨x,fun y hy => ?_⟩
    let V := univ.filter fun i => x y < x i
    have inter : V ∩ nbr T y = if y ∈ U then X ∩ nbr T y else ∅ := by
      ext j
      by_cases hj : j ∈ nbr T y
      · have hn := disjoint_left.mp (hi y hy) hj
        simp only [mem_inter,V,mem_filter,mem_univ,hj,true_and,and_true]
        by_cases hu : y ∈ U <;> by_cases he : j ∈ X
        · simp [hu,he,hj,lt y j (by norm_num [r,hy,hu,hn,he])]
        all_goals simp [hu,he,hj,not_lt.mpr (lt j y (by norm_num [r,hy,hu,hn,he])).le]
      · split <;> simp [hj]
    rw [label_marginal hc x y V (by simp [V]) (fun _ => @inj _ _),
      marginal_local y _ V (all_nbr hc y) (by simp [V]),inter]
    by_cases hu : y ∈ U <;> simp [hu,ha y hy]
  choose x hx using aux
  rw [← card_powerset]
  refine le_trans ?_ (paths_le T)
  refine card_le_card_of_injOn (fun U => trace T (x U)) (fun U _ => trace_mem _ _) ?_
  intro U hu V hv e
  have eq := label_eq (show trace T (x U) = trace T (x V) from e)
  ext y
  by_cases hy : y ∈ Y
  · rw [← hx U y hy,← hx V y hy,eq]
  · simp [notMem_mono (mem_powerset.mp hu) hy,notMem_mono (mem_powerset.mp hv) hy]

theorem paths_exponent {T : CTree d} (hc : Continuous T.eval) {Y X : Finset (Fin d)}
    (hi : ∀ y ∈ Y, Disjoint (nbr T y) Y)
    (ha : ∀ y ∈ Y, marginal T.eval y (X ∩ nbr T y) ≠ marginal T.eval y ∅)
    {m : ℝ} (hm : (T.leaves : ℝ) ≤ (2 : ℝ) ^ m) : (Y.card : ℝ) ≤ m := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  rw [Real.rpow_natCast]
  exact le_trans (by exact_mod_cast active_paths hc hi ha) hm

theorem weight_sum {α : Type} (U : Finset α) (q : ℝ) :
    (∑ X ∈ U.powerset, q ^ X.card) = (q + 1) ^ U.card := by
  classical
  simpa using (prod_add (fun _ : α => q) (fun _ => 1) U).symm

theorem weight_event {A S : Finset (Fin d)} (hs : S ⊆ A) {q B : ℝ} (hq : 0 < q)
    (hb : (q+1)^A.card ≤ B*q^S.card) (hp : 0 < B) :
    (q+1)^d ≤ B * ∑ X ∈ (univ : Finset (Fin d)).powerset,
      if X ∩ A = S then q^X.card else 0 := by
  let C := Aᶜ.powerset
  let f := fun X : Finset (Fin d) => S ∪ X
  let g := fun X : Finset (Fin d) => if X ∩ A = S then q^X.card else 0
  have step (X) (hX : X ∈ C) : f X ∩ A = S := by
    have h := mem_powerset.mp hX
    ext i
    simp only [f,mem_inter,mem_union]
    exact ⟨fun e => e.1.resolve_right (fun hx => mem_compl.mp (h hx) e.2),fun e => ⟨.inl e,hs e⟩⟩
  have inj : Set.InjOn f C := by
    intro X hX Z hZ e
    have a := mem_powerset.mp hX
    have b := mem_powerset.mp hZ
    ext i
    by_cases hi : i ∈ A
    · exact iff_of_false (fun h => mem_compl.mp (a h) hi) (fun h => mem_compl.mp (b h) hi)
    · simpa [f,mt (@hs i) hi] using (show i ∈ f X ↔ i ∈ f Z by rw [e])
  have he : (∑ X ∈ C.image f, g X) = q^S.card * (q+1)^Aᶜ.card := by
    rw [sum_image inj,← weight_sum,mul_sum]
    refine sum_congr rfl fun X hX => ?_
    have dis : Disjoint S X := disjoint_left.mpr fun i hi hj =>
      mem_compl.mp (mem_powerset.mp hX hj) (hs hi)
    rw [show g (f X) = q^(f X).card from if_pos (step X hX)]
    rw [show f X = S ∪ X from rfl,card_union_of_disjoint dis,pow_add]
  have sub : C.image f ⊆ (univ : Finset (Fin d)).powerset := by simp
  have bound := sum_le_sum_of_subset_of_nonneg (f := g) sub
    (by intros; unfold g; split <;> positivity)
  rw [he] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound hp.le)
  rw [← mul_assoc]
  have e : A.card + Aᶜ.card = d := by simp
  have := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (q+1)^Aᶜ.card)
  rwa [← pow_add,e] at this

/-- Sum the weights of all prescribed intersections, first by coordinate
and then by subset. -/
theorem weighted_bound {T : CTree d} (hc : Continuous T.eval) {Y : Finset (Fin d)}
    (hi : ∀ y ∈ Y, Disjoint (nbr T y) Y) (S : Fin d → Finset (Fin d))
    (hs : ∀ y ∈ Y, S y ⊆ nbr T y) (ha : ∀ y ∈ Y, marginal T.eval y (S y) ≠ marginal T.eval y ∅)
    {m q B : ℝ} (hm : (T.leaves : ℝ) ≤ (2 : ℝ) ^ m) (hq : 0 < q) (hp : 0 < B)
    (hb : ∀ y ∈ Y, (q+1)^(nbr T y).card ≤ B*q^(S y).card) :
    (Y.card : ℝ) ≤ B * m := by
  have a := sum_le_sum (s := Y) fun y hy => weight_event (hs y hy) hq (hb y hy) hp
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at a
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (q+1)^d)
  apply a.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [show (q+1)^d = ∑ X ∈ (univ : Finset (Fin d)).powerset, q^X.card by rw [weight_sum,card_univ,Fintype.card_fin],mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine paths_exponent hc (X := X) ?_ ?_ hm
  · exact fun y hy => (hi y (mem_filter.mp hy).1).mono_right (filter_subset ..)
  · intro y hy
    rw [(mem_filter.mp hy).2]
    exact ha y (mem_filter.mp hy).1

end ComparisonTree
