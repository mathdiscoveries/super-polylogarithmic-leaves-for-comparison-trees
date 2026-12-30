/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Estimates
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Active
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Slices

/-! # The explicit unrestricted lower bound -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open scoped Classical
open Real

theorem large_cost {T : CTree d} (hc : Continuous T.eval)
    {Y : Finset (Fin d)} (hi : ∀ y ∈ Y, Disjoint (nbr T y) Y)
    (S : Fin d → Finset (Fin d)) (hs : ∀ y, S y ⊆ nbr T y)
    (ha : ∀ y, marginal T.eval y (S y) ≠ marginal T.eval y ∅)
    (hmin : ∀ y U, U ⊂ S y → marginal T.eval y U = marginal T.eval y ∅)
    (he : ∀ y ∈ Y, marginal T.eval y (nbr T y) = marginal T.eval y ∅)
    {s l D : ℝ} (hD : E ((s+l)/2-1) = D)
    (hl : ∀ y ∈ Y, 2*s + 2*l - 3 ≤ (S y).card) :
    (Y.card : ℝ) * (2*D^2) ≤ T.leaves := by
  let F := fun y => both T Y (S y) y
  have dis : (Y : Set (Fin d)).PairwiseDisjoint F := by
    intro y hy z hz ne
    exact both_disjoint hc hy ne ((hi y hy).mono_left (hs y)) ((hi z hz).mono_left (hs z))
      (ha y) (all_nbr hc y) (hi y hy) (he y hy)
  have sub : Y.biUnion F ⊆ paths T := by
    intro u hu
    obtain ⟨y,_,h⟩ := mem_biUnion.mp hu
    rcases mem_union.mp h with e|e <;> exact (mem_filter.mp e).1
  have bound := (card_le_card sub).trans (paths_le T)
  rw [card_biUnion dis] at bound
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (show (∑ i ∈ Y, ((F i).card : ℝ)) ≤ T.leaves by exact_mod_cast bound)
  exact sum_le_sum fun y hy => large_estimate hD (hl y hy)
    (both_card hc hy ((hi y hy).mono_left (hs y)) (ha y) (hmin y))

theorem lower_large {T : CTree d} (hd : 2 ≤ d) (hc : Continuous T.eval)
    (hn : ¬ Separable T.eval) {s l D : ℝ} (hs : 4 ≤ s) (hl : E l = s)
    (hD : E ((s+l)/2-1) = D) (he : E (s^2) = d) :
    (d : ℝ)*D/4 ≤ T.leaves := by
  by_contra! h
  obtain ⟨lo,up⟩ := log_estimate hs hl
  have dp : 4 ≤ D := by rw [← hD,← E_two,E_le]; linarith
  have pos : 0 < D := by linarith
  obtain ⟨Y,hy,hi⟩ := sparse pos h
  have hm : (T.leaves : ℝ) ≤ E (2*s^2) := by
    apply le_trans h.le
    apply le_trans (show (d : ℝ)*D/4 ≤ d*D by nlinarith [Nat.cast_nonneg (α := ℝ) d])
    rw [← he,← hD,← E_add,E_le]
    nlinarith
  choose S hsub ha hmin using witness_set hd hc hn
  let B := E (s^2 - s/2 - 5*l/2 - 3)
  have hb : 2 ≤ B := by
    unfold B
    conv_lhs => rw [← E_one]
    rw [E_le]
    nlinarith
  obtain ⟨q,hq,hbias⟩ := bias_estimate hs hl hD
  let P := fun y => 2*s + 2*l - 3 ≤ ((S y).card : ℝ)
  let Q := fun y => marginal T.eval y (nbr T y) = marginal T.eval y ∅
  let V := Y.filter P
  let U := V.filter Q
  have small : ((Y.filter (fun y => ¬ P y)).card : ℝ) ≤ B*(2*s^2) := by
    refine weighted_bound hc ?_ S (fun y _ => hsub y) (fun y _ => ha y) hm hq
      (by linarith) ?_
    · exact fun y ey => (hi y (mem_filter.mp ey).1).2.mono_right (filter_subset ..)
    · exact fun y ey => hbias _ _ (hi y (mem_filter.mp ey).1).1 (lt_of_not_ge (mem_filter.mp ey).2)
  have sub : V ⊆ Y := filter_subset ..
  have diff : ((V.filter (fun y => ¬ Q y)).card : ℝ) ≤ 2*s^2 := by
    refine paths_exponent hc (X := univ) ?_ ?_ hm
    · exact fun y ey => (hi y (sub (mem_filter.mp ey).1)).2.mono_right ((filter_subset ..).trans sub)
    · intro y ey
      rw [univ_inter]
      exact (mem_filter.mp ey).2
  have eq : (U.card : ℝ) + (V.filter (fun y => ¬ Q y)).card +
      (Y.filter (fun y => ¬ P y)).card = Y.card := by
    exact_mod_cast (show U.card + (V.filter (fun y => ¬ Q y)).card +
      (Y.filter (fun y => ¬ P y)).card = Y.card by
      unfold U; rw [card_filter_add_card_filter_not]; exact card_filter_add_card_filter_not ..)
  have hU : (Y.card : ℝ) ≤ U.card + 3/2*(B*(2*s^2)) := by
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg s)]
  have budget : B * (2*s^2) * D * 8 = d := (E_budget hl hD).trans he
  have cover : (d : ℝ) ≤ 5/2 * D * Y.card := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Y.card]
  have many : (d : ℝ) ≤ 5 * U.card * D := by
    nlinarith [mul_le_mul_of_nonneg_right hU pos.le, Nat.cast_nonneg (α := ℝ) d]
  have cost : (U.card : ℝ) * (2*D^2) ≤ T.leaves := by
    refine large_cost hc ?_ S hsub ha hmin (fun y ey => (mem_filter.mp ey).2) hD ?_
    · exact fun y ey => (hi y (sub (mem_filter.mp ey).1)).2.mono_right ((filter_subset ..).trans sub)
    · exact fun y ey => (mem_filter.mp (mem_filter.mp ey).1).2
  nlinarith [mul_le_mul_of_nonneg_right many pos.le, mul_nonneg
    (Nat.cast_nonneg (α := ℝ) U.card) (sq_nonneg D)]

/-- Theorem 1. Every continuous tree computing a nonseparable function obeys
the explicit lower bound, starting at dimension two. -/
theorem lambda_superpolylog (d : ℕ) (hd : 2 ≤ d) (T : CTree d)
    (hc : Continuous T.eval) (hns : ¬ Separable T.eval) :
    (1 / 8 : ℝ) * d * (Real.logb 2 d) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 d)) ≤ T.leaves := by
  let n := Real.logb 2 d
  let s := Real.sqrt n
  have dp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have np : 1 ≤ n := (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by linarith)).mpr
    (by rw [rpow_one]; exact dp)
  have sn : s^2 = n := sq_sqrt (by linarith)
  have sp : 0 ≤ s := sqrt_nonneg _
  have rt : n ^ ((1:ℝ)/4) = Real.sqrt s := by
    unfold s
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (by linarith : 0 ≤ n)]
    norm_num
  change (1/8:ℝ) * d * n^((1:ℝ)/4) * E (1/2*s) ≤ _
  rw [rt]
  by_cases h : s ≤ 4
  · have b : E (1/2*s) ≤ 4 := by rw [← E_two,E_le]; linarith
    have c : Real.sqrt s ≤ 2 := by nlinarith [sq_sqrt sp]
    have g := mul_le_mul c b (E_pos _).le (by norm_num)
    have f : (d : ℝ) ≤ T.leaves := by exact_mod_cast linear_bound hd T hc hns
    nlinarith [mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ (d : ℝ))]
  let l := Real.logb 2 s
  have el : E l = s := rpow_logb (by norm_num) (by norm_num) (by linarith)
  have en : E (s^2) = d := by
    rw [sn]
    exact rpow_logb (by norm_num) (by norm_num) (by linarith)
  have es : Real.sqrt s = E (l/2) := by
    rw [← el,sqrt_eq_rpow]
    unfold E
    rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  have ed : E ((s+l)/2-1) * 2 = E (l/2) * E (1/2*s) := by
    calc
      _ = E ((s+l)/2-1) * E 1 := by rw [E_one]
      _ = _ := by rw [← E_add,← E_add]; congr 1; ring
  rw [es,mul_assoc _ (E _),← ed]
  apply le_trans _ (lower_large hd hc hns (le_of_not_ge h) el rfl en)
  exact le_of_eq (by ring)

end ComparisonTree
