/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Real estimates for the weighted counting argument -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open Real

/-- Binary exponential in the estimates below. -/
def E (x : ℝ) : ℝ := (2 : ℝ)^x

theorem E_pos (x : ℝ) : 0 < E x := rpow_pos_of_pos (by norm_num) _

theorem E_le {x y : ℝ} : E x ≤ E y ↔ x ≤ y :=
  rpow_le_rpow_left_iff (by norm_num)

theorem E_add (x y : ℝ) : E (x+y) = E x * E y := rpow_add (by norm_num) _ _

theorem E_pow (x : ℝ) (n : ℕ) : E x ^ n = E (x*n) := by
  unfold E
  rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]

theorem E_one : E 1 = 2 := by simp [E]
theorem E_two : E 2 = 4 := by norm_num [E]
theorem E_three : E 3 = 8 := by norm_num [E]
theorem E_five : E 5 = 32 := by norm_num [E]

theorem log_estimate {s l : ℝ} (hs : 4 ≤ s) (hl : E l = s) : 2 ≤ l ∧ l ≤ s/2 := by
  have h : 2 ≤ l := E_le.mp (by rwa [hl,E_two])
  refine ⟨h,?_⟩
  have a := add_one_le_exp ((l-2)*log 2)
  rw [mul_comm (l-2) (log 2),← rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at a
  change log 2*(l-2) + 1 ≤ E (l-2) at a
  have b : E (l-2)*4 = s := by rw [← E_two,← E_add,sub_add_cancel,hl]
  nlinarith [Real.log_two_gt_d9]

theorem E_budget {s l D : ℝ} (hl : E l = s) (hD : E ((s+l)/2-1) = D) :
    E (s^2 - s/2 - 5*l/2 - 3) * (2*s^2) * D * 8 = E (s^2) := by
  have a : E (1+l*2) = 2*s^2 := by
    rw [E_add,E_one,← show E l ^ 2 = E (l*2) by simpa using E_pow l 2,hl]
  rw [← a,← hD,← E_three,← E_add,← E_add,← E_add]
  congr 1
  ring

theorem large_estimate {s l D : ℝ} (hD : E ((s+l)/2-1) = D)
    {a n : ℕ} (ha : 2*s + 2*l - 3 ≤ a) (hn : 2 ^ (a+1) ≤ n^2) :
    2*D^2 ≤ n := by
  have h : (2*D^2)^2 = E (2*s + 2*l - 2) := by
    rw [← hD,← E_one, E_pow,← E_add,E_pow,E_one]
    push_cast
    congr 1
    ring
  have he : E (2*s + 2*l - 2) ≤ (n : ℝ)^2 := by
    apply le_trans (b := E ((a+1 : ℕ) : ℝ)) (E_le.mpr (by push_cast; linarith))
    unfold E
    rw [rpow_natCast]
    exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem bias_estimate {s l D : ℝ} (hs : 4 ≤ s) (hl : E l = s) (hD : E ((s+l)/2-1) = D) :
    ∃ q : ℝ, 0 < q ∧ ∀ t a : ℕ, (t : ℝ) ≤ D → (a : ℝ) < 2*s + 2*l - 3 →
      (q+1)^t ≤ E (s^2 - s/2 - 5*l/2 - 3) * q^a := by
  obtain ⟨lo,up⟩ := log_estimate hs hl
  by_cases h : D ≤ 2*s
  · refine ⟨1,by norm_num,fun t a ht _ => ?_⟩
    rw [one_pow,mul_one,one_add_one_eq_two,← rpow_natCast]
    apply E_le.mpr
    by_cases h5 : 5 ≤ s
    · nlinarith
    have hd : 4*D^2 ≤ 32*s := by
      have p : E (2 + (s+l)/2*2 - 2) ≤ E (5+l) := E_le.mpr (by linarith)
      rw [show 2 + (s+l)/2*2 - 2 = 2 + ((s+l)/2-1)*2 by ring,E_add,E_two,
        ← show E ((s+l)/2-1)^2 = E (((s+l)/2-1)*2) by simpa using E_pow ((s+l)/2-1) 2,
        hD,E_add,E_five,hl] at p
      exact p
    have : D ≤ 3*s/2 := by nlinarith
    nlinarith
  · let b := 2 + l/2 - s/2
    let q := E b
    have eq : q*D = 2*s := by
      unfold q b
      rw [← hD,← E_add,show 2 + l/2 - s/2 + ((s+l)/2-1) = 1 + l by ring,E_add,E_one,hl]
    have bp : b ≤ 0 := by
      apply E_le.mp
      have : E 0 = 1 := by simp [E]
      rw [this]
      change q ≤ 1
      nlinarith
    refine ⟨q,E_pos _,fun t a ht ha => ?_⟩
    have hu : (q+1)^t ≤ E (3*s) := by
      apply le_trans (pow_le_pow_left₀ (by linarith [show 0 < q from E_pos _]) (add_one_le_exp q) t)
      rw [← exp_nat_mul,E,rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp]
      nlinarith [show 0 < q from E_pos _,log_two_gt_d9]
    apply hu.trans
    unfold q
    rw [E_pow,← E_add]
    apply E_le.mpr
    have m := mul_le_mul_of_nonpos_left ha.le bp
    unfold b at *
    nlinarith

end ComparisonTree
