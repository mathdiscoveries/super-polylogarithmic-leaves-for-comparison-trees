/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Choosing the block count and bounding the resulting powers -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open Real

theorem group_count (hd : 6 ≤ d) :
    ∃ s, 5*(s+1) < d ∧ d ≤ 5*(s+1)+10^(s+1) ∧ 5*s+10^s < d := by
  have h : ∃ n : ℕ, d ≤ 5*n+10^n := ⟨d,(by omega : d ≤ 5*d).trans (Nat.le_add_right _ _)⟩
  have a := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e] at a; simp at a; omega
  | succ s =>
    rw [e] at a
    have k := Nat.find_min h (m:=s) (by rw [e]; omega)
    refine ⟨s,?_,a,by omega⟩
    cases s with
    | zero => omega
    | succ n =>
      have u : 10 ≤ (10:ℕ)^(n+1) := Nat.le_self_pow (by omega) _
      omega

theorem raw_budget (s : ℕ) (hd : 6 ≤ d) (hs : 5*s+10^s < d) :
    80^(s+1) ≤ 16*d*32^s := by
  match s with
  | 0 => simp; omega
  | 1 => norm_num at hs ⊢; omega
  | n+2 =>
    have h : 5*80^(n+2) ≤ 320^(n+2) := by
      rw [show (320:ℕ) = 4*80 by rfl,mul_pow]
      exact Nat.mul_le_mul_right _ (le_trans (by decide : 5 ≤ 4^2)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [show (320:ℕ)=10*32 by rfl,mul_pow] at h
    have a := h.trans (Nat.mul_le_mul_right _ (show 10^(n+2) ≤ d by omega))
    rw [pow_succ]
    linarith

theorem budget_bound (s r : ℕ) (hd : 6 ≤ d) (hs : 5*s+10^s < d) (hr : r ≤ d) :
    ((r*32^(s+1) + 80^(s+1) : ℕ) : ℝ) ≤ 48 * (d:ℝ)^logb 10 320 := by
  have a : r*32^(s+1)+80^(s+1) ≤ 48*d*32^s := by
    have h := Nat.mul_le_mul_right (32^(s+1)) hr
    rw [pow_succ] at h ⊢
    linarith [raw_budget s hd hs]
  have p : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have e : logb 10 320 = 1 + logb 10 32 := by
    rw [show (320:ℝ) = 10*32 by norm_num,logb_mul (by norm_num) (by norm_num),
      logb_self_eq_one (by norm_num)]
  have b : (32:ℝ)^s ≤ (d:ℝ)^logb 10 32 := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 10^s)
      (show (10:ℝ)^s ≤ d by exact_mod_cast (show 10^s ≤ d by omega))
      (logb_pos (by norm_num : (1:ℝ)<10) (by norm_num : (1:ℝ)<32)).le
    rwa [← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) (by norm_num)] at h
  rw [e,Real.rpow_add p,Real.rpow_one,← mul_assoc]
  exact le_trans (by exact_mod_cast a : _ ≤ 48*(d:ℝ)*32^s)
    (mul_le_mul_of_nonneg_left b (by positivity))

theorem exponent_lt : Real.logb 10 320 < 2.5052 := by
  rw [logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 10) (by norm_num)]
  by_contra! e
  have h := pow_le_pow_left₀ (by positivity) e 2500
  rw [← Real.rpow_mul_natCast (by norm_num),
    show (2.5052:ℝ) * ((2500:ℕ):ℝ) = ((6263:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  have q : (10:ℕ)^6263 ≤ 320^2500 := by exact_mod_cast h
  exact (by decide +kernel : ¬ (10:ℕ)^6263 ≤ 320^2500) q

end ComparisonTree
