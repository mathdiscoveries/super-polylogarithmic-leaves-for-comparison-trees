/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Convex

/-! # Products of leaf counts in linear representations -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

variable {k : ℕ}

theorem simultaneous_merge (T : Fin k → CTree d) (hc : ∀ r, Continuous (T r).eval)
    (hs : ∀ r, ConvexOn ℝ Set.univ (T r).eval ∨ ConcaveOn ℝ Set.univ (T r).eval)
    (S : Finset (Fin k)) :
    ∃ q : Fin d → Fin d, 2 ^ (d - countBlocks q) ≤ ∏ r ∈ S, (T r).leaves ∧
      ∀ r ∈ S, ∀ i j, (interactionGraph (T r).eval).Adj i j → q i = q j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id,by simp [count_id],by simp⟩
  | @insert a S ha ih =>
    obtain ⟨p,hp,he⟩ := ih
    obtain ⟨q,hq,hn,hu⟩ := convex_merge (hc a) (hs a) p
    refine ⟨q,?_,?_⟩
    · rw [prod_insert ha]
      refine le_trans ?_ (Nat.mul_le_mul hn hp)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro r hr i j hij
      rcases mem_insert.mp hr with rfl|hr
      · exact hu i j hij
      · exact hq i j (he r hr i j hij)

/-- The same partition works for the whole linear combination. -/
theorem size_of_sum {c : ℕ} (hd : 1 ≤ d) (α : Fin k → ℝ) (T : Fin k → CTree d)
    (hc : ∀ r, Continuous (T r).eval) (b : Fin d → Fin c) (hb : Function.Surjective b)
    (he : ∀ r i j, (interactionGraph (T r).eval).Adj i j → b i = b j) :
    c ∈ sizes (fun x => ∑ r, α r * (T r).eval x) := by
  let s₀ := b ⟨0,hd⟩
  let A (s) := univ.filter fun i => b i = s
  refine size_of_local (Nat.zero_lt_of_lt s₀.isLt) b hb
    (fun s x => ∑ r, α r * ((∑ i ∈ A s, marginal (T r).eval i (above x i) * x i) +
      if s = s₀ then (T r).eval 0 else 0)) ?_ _ ?_
  · intro s x y h
    refine sum_congr rfl fun r _ => congrArg (α r * ·) (congrArg (· + _)
      (sum_congr rfl fun i hi => ?_))
    have bi := (mem_filter.mp hi).2
    have ha : ∀ j, (interactionGraph (T r).eval).Adj i j → j ∈ A s :=
      fun j hj => mem_filter.mpr ⟨mem_univ _, (he r i j hj).symm.trans bi⟩
    have eq : above x i ∩ A s = above y i ∩ A s := by
      ext j
      by_cases hj : b j = s
      · simp [above,A,hj,h i bi,h j hj]
      · simp [A,hj]
    rw [marginal_local i _ _ ha (by simp [above]), eq,
        ← marginal_local i _ (above y i) ha (by simp [above]),h i bi]
  · intro x
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    unfold A
    rw [← mul_sum,sum_add_distrib,sum_fiberwise,representation (hc r) x]
    simp

/-- Theorem 2(3). A nonseparable real linear combination of continuous
convex or concave tree outputs forces both a product bound and a large term. -/
theorem decomposition_barrier (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (α : Fin k → ℝ) (T : Fin k → CTree d)
    (hc : ∀ r, Continuous (T r).eval)
    (hs : ∀ r, ConvexOn ℝ Set.univ (T r).eval ∨ ConcaveOn ℝ Set.univ (T r).eval)
    (hns : ¬ Separable (fun x => ∑ r, α r * (T r).eval x)) :
    2 ^ (d - 1) ≤ ∏ r, (T r).leaves ∧
    ∃ r, (2 : ℝ) ^ (((d : ℝ) - 1) / k) ≤ (T r).leaves := by
  obtain ⟨q,hn,he⟩ := simultaneous_merge T hc hs univ
  obtain ⟨b,hb,hu⟩ := count_surj q
  have hsize := size_of_sum (by omega) α T hc b hb
    (fun r i j e => hu i j (he r (mem_univ _) i j e))
  have hq : countBlocks q = 1 := le_antisymm
    (le_of_not_gt fun h => hns (sep_of_size h hsize)) hsize.1
  rw [hq] at hn
  refine ⟨hn,?_⟩
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset (Fin k)) (fun r => (T r).leaves)
    ⟨⟨0,hk⟩,mem_univ _⟩
  have hp := hn.trans (prod_le_pow_card univ _ _ ha)
  rw [card_univ,Fintype.card_fin] at hp
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine ⟨a,le_of_not_gt fun h => ?_⟩
  have hl := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (show k ≠ 0 by omega)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), div_mul_cancel₀ _ hk',
    ← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ d), Real.rpow_natCast] at hl
  exact hl.not_ge (by exact_mod_cast hp)

end ComparisonTree
