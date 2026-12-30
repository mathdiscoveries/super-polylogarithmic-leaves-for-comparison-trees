/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Growth
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Cones
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Polynomial
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Attainment
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Forced
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Barrier
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Minimal

/-! # Results on continuous comparison trees -/

@[expose] public noncomputable section

namespace ComparisonTree

/-- Theorems 1 and 4. The unrestricted minimum lies between the explicit
super-polylogarithmic factor times dimension and the polynomial upper bound.
Together with the two exponential minima this gives the convexity gap. -/
theorem lambda_bounds (d : ℕ) (hd : 2 ≤ d) :
    (1 / 8 : ℝ) * d * (Real.logb 2 d) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 d)) ≤ leastLeaves d (fun _ => True) ∧
    (leastLeaves d (fun _ => True) : ℝ) ≤ 48 * (d : ℝ) ^ (Real.logb 10 320) := by
  obtain ⟨T,hc,hn,hu,_⟩ := polynomial_construction d hd
  refine ⟨least_lower hd,le_trans (Nat.cast_le.mpr ?_) hu⟩
  exact Nat.sInf_le ⟨T,hc,hn,trivial,rfl⟩

end ComparisonTree

namespace ComparisonTree

/-- The three-coordinate expansion in Lemma 1.3 also works for repeated indices. -/
theorem kink_difference {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i j k : Fin d)
    (S : Finset (Fin d)) :
    kink f i j S - kink f i j (insert k S) =
      kink f i k S - kink f i k (insert j S) ∧
    kink f i k S - kink f i k (insert j S) =
      kink f j k S - kink f j k (insert i S) := by
  simp only [kink, Finset.insert_comm j i, Finset.insert_comm k j, Finset.insert_comm k i]
  constructor <;> ring

end ComparisonTree
