/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Attainment
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Routing
public import SuperPolylogarithmicLeafLowerBoundNonseparable.UpperEstimates

/-! # Polynomial upper bound in every dimension from two onward -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Theorem 4. In each dimension at least two a continuous nonseparable
tree achieves the polynomial upper bound with the stated strict comparison. -/
theorem polynomial_construction (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : CTree d, Continuous T.eval ∧ ¬ Separable T.eval ∧
      (T.leaves : ℝ) ≤ 48 * (d : ℝ) ^ (Real.logb 10 320) ∧
      48 * (d : ℝ) ^ (Real.logb 10 320) < 48 * (d : ℝ) ^ (2.5052 : ℝ) := by
  have h : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have e := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h exponent_lt)
    (by norm_num : (0:ℝ) < 48)
  by_cases hi : 6 ≤ d
  · obtain ⟨s,hs,hu,hv⟩ := group_count hi
    let r := d - 5*(s+1)
    haveI : NeZero r := ⟨by unfold r; omega⟩
    obtain ⟨L⟩ := Layout.exists_layout (g := s+1) (r := r)
      (show d = _ from (Nat.add_sub_of_le hs.le).symm) (by unfold r; omega)
    obtain ⟨T,hT,ht⟩ := L.tree_cost
    refine ⟨T,hT ▸ L.continuous_total,hT ▸ L.nonsep,?_,e⟩
    exact le_trans (Nat.cast_le.mpr ht) (budget_bound s r hi hv (Nat.sub_le ..))
  · obtain ⟨T,_,hc,hn,_,ht⟩ := max_full hd
    refine ⟨T,hc,hn,?_,e⟩
    have hle : T.leaves ≤ 2^4 := ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have a := Real.one_le_rpow h.le
      (Real.logb_pos (by norm_num : (1:ℝ)<10) (by norm_num : (1:ℝ)<320)).le
    have b : (T.leaves:ℝ) ≤ 2^4 := by exact_mod_cast hle
    linarith

end ComparisonTree
