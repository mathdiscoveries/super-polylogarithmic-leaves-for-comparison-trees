/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Lower
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Attainment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Growth of the unrestricted minimum -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open Filter Real

theorem least_lower (hd : 2 ≤ d) :
    (1 / 8 : ℝ) * d * (Real.logb 2 d) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 d)) ≤ leastLeaves d (fun _ => True) := by
  obtain ⟨T,_,hc,hn,_⟩ := max_full hd
  let S := {n : ℕ | ∃ U : CTree d, Continuous U.eval ∧ ¬ Separable U.eval ∧ True ∧ U.leaves = n}
  obtain ⟨U,hu,hs,_,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,T,hc,hn,trivial,rfl⟩)
  unfold leastLeaves
  change _ ≤ ((sInf S : ℕ) : ℝ)
  rw [← he]
  exact lambda_superpolylog d hd U hu hs

/-- Theorem 1. For every fixed positive real exponent the ratio of the
unrestricted minimum to dimension times that power of the binary logarithm
tends to positive infinity. -/
theorem lambda_omega (k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun d : ℕ =>
      (leastLeaves d (fun _ => True) : ℝ) / ((d : ℝ) * (Real.logb 2 d) ^ k))
      Filter.atTop Filter.atTop := by
  let b := log 2 / 2
  have hb : 0 < b := by unfold b; linarith [log_two_gt_d9]
  have ht : Tendsto (fun d : ℕ => Real.sqrt (logb 2 d)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop)
  have h := ((tendsto_exp_mul_div_rpow_atTop (2*k) b hb).comp ht).const_mul_atTop
    (by norm_num : (0:ℝ) < 1/8)
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [eventually_ge_atTop 2] with d hd
  have dp : (2:ℝ) ≤ d := by exact_mod_cast hd
  let n := logb 2 d
  have np : 1 ≤ n := (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by linarith)).mpr
    (by rw [rpow_one]; exact dp)
  have pn : 0 < n := by linarith
  have a : (Real.sqrt n) ^ (2*k) = n^k := by
    rw [sqrt_eq_rpow,← rpow_mul pn.le,show (1:ℝ)/2*(2*k) = k by ring]
  have e : exp (b * Real.sqrt n) = (2:ℝ) ^ ((1/2 : ℝ) * Real.sqrt n) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold b
    congr 1
    ring
  change 1/8 * (exp (b * Real.sqrt n) / (Real.sqrt n)^(2*k)) ≤
    (leastLeaves d (fun _ => True) : ℝ) / ((d : ℝ)*n^k)
  have pd : 0 < (d : ℝ) := by linarith
  rw [a,e,le_div_iff₀ (by positivity)]
  apply le_trans _ (least_lower hd)
  have nz := (rpow_pos_of_pos pn k).ne'
  calc
    _ = (1/8:ℝ) * d * 1 * (2:ℝ)^((1/2:ℝ)*Real.sqrt n) := by field_simp
    _ ≤ _ := by
      have : (0:ℝ) < d := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (one_le_rpow np (by norm_num : (0:ℝ) ≤ 1/4)) (by positivity)) (by positivity)

end ComparisonTree
