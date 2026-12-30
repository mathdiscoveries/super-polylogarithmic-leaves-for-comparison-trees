/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Binomial
public import SuperPolylogarithmicLeafLowerBoundNonseparable.GateSum

/-! # The quadratic and logarithmically strengthened cone bounds -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

theorem cone_term (a b q : ℕ) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (m : ℝ) :
    2*m*q ≤ m^2 * mass a b + (9/2:ℝ)*(2^(q-1)*2^(a+b-2)) := by
  have h := cone_ineq (a+b) b q (by omega) (by omega) hq
  refine le_trans ?_ (add_le_add (le_refl _) h)
  have p : (0:ℝ) < (a+b).choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ a+b)
  unfold mass
  field_simp
  nlinarith only [sq_nonneg (m-q*((a+b).choose b : ℝ))]

/-- Theorem 3(1–2). For disjoint cones the leaf count dominates the sum
of the contributions from each cone and a quadratic in the private count. -/
theorem cone_bounds (d t N : ℕ) (ht : 2 ≤ t) (hd : t < d) (hN : 1 ≤ N)
    (A B Y : Fin N → Finset (Fin d)) (hg : DisjointGates t A B Y)
    (T : CTree d) (hc : Continuous T.eval) (hf : T.eval = gated t A B Y hg) :
    (∑ a, 2 ^ ((Y a).card - 1) * 2 ^ ((A a).card + (B a).card - 2)) ≤ T.leaves ∧
    (2 / 9 : ℝ) * ((d : ℝ) - t) ^ 2 ≤ T.leaves := by
  have h := gate_sum hc hg hf
  refine ⟨h,?_⟩
  let m := (d:ℝ) - t
  have e : ∑ a, ((Y a).card:ℝ) = m := by
    rw [← Nat.cast_sum,private_card hd hg,Nat.cast_sub hd.le]
  have u := sum_le_sum (s := univ) fun a _ =>
    cone_term _ _ _ (card_pos.mpr (hg.1 a).1) (card_pos.mpr (hg.1 a).2.1)
      (card_pos.mpr (hg.1 a).2.2.2.2) m
  rw [← mul_sum,e,sum_add_distrib,← mul_sum,← mul_sum] at u
  have v : (∑ a, (2:ℝ)^((Y a).card-1)*2^((A a).card+(B a).card-2)) ≤ T.leaves := by
    exact_mod_cast h
  change (2/9:ℝ)*m^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left (gate_mass hg) (sq_nonneg m)]

theorem single_term (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    {m : ℝ} (hp : 0 < m) (hm : m ≤ (a+b).choose b) :
    m * Real.sqrt (Real.logb 2 m) ≤ 4*2^(a+b-2) := by
  have he : (4:ℝ)*2^(a+b-2) = 2^(a+b) := by
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ a+b)]
  rw [he]
  have hlog : Real.logb 2 m ≤ ((a+b:ℕ):ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp, Real.rpow_natCast]
    exact hm.trans (by exact_mod_cast Nat.choose_le_two_pow (a+b) b)
  refine le_trans (mul_le_mul hm (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) (by positivity)) ?_
  have q : ((a+b:ℕ):ℝ) * ((a+b).choose b:ℝ)^2 ≤ ((2:ℝ)^(a+b))^2 := by
    exact_mod_cast choose_sq (a+b) b
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,Real.sq_sqrt (by positivity),mul_comm]

/-- Theorem 3(3). Logarithmic improvement for at least four disjoint cones
with exactly one private coordinate each. -/
theorem single_private_bound (d t N : ℕ) (ht : 2 ≤ t) (hd : t < d) (hN : 4 ≤ N)
    (A B Y : Fin N → Finset (Fin d)) (hg : DisjointGates t A B Y)
    (hq : ∀ a, (Y a).card = 1)
    (T : CTree d) (hc : Continuous T.eval) (hf : T.eval = gated t A B Y hg) :
    N = d - t ∧ (1 / 16 : ℝ) * (N : ℝ) ^ 2 *
      Real.sqrt (Real.logb 2 ((N : ℝ) / 2)) ≤ T.leaves := by
  have e := private_card hd hg
  simp [hq] at e
  refine ⟨e,?_⟩
  have h := gate_sum hc hg hf
  simp only [hq,Nat.sub_self,pow_zero,one_mul] at h
  let m := (N:ℝ)/2
  have mp : 0 < m := by
    unfold m
    have : 0 < N := by omega
    positivity
  let J := univ.filter fun a => m ≤ (((A a).card+(B a).card).choose (B a).card : ℝ)
  have size : m ≤ J.card := by
    have u : (Jᶜ.card:ℝ) ≤ m * ∑ a, mass (A a).card (B a).card := by
      rw [mul_sum]
      have v : (Jᶜ.card:ℝ) = ∑ _a ∈ Jᶜ, (1:ℝ) := by simp
      rw [v]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ Jᶜ)
        (by intros; unfold mass; positivity))
      refine sum_le_sum fun a ha => ?_
      simp only [J,mem_compl,mem_filter,mem_univ,true_and,not_le] at ha
      unfold mass
      rw [← mul_div_assoc,mul_one,le_div_iff₀,one_mul]
      · exact ha.le
      · exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
    have w : (Jᶜ.card:ℝ) + J.card = N := by
      exact_mod_cast
        (show Jᶜ.card + J.card = N by simp)
    have z := u.trans (mul_le_mul_of_nonneg_left (gate_mass hg) mp.le)
    unfold m at *
    linarith
  have v : (∑ a, (2:ℝ)^((A a).card+(B a).card-2)) ≤ T.leaves := by exact_mod_cast h
  have u := sum_le_sum (s := J) fun a ha =>
    single_term _ _ (card_pos.mpr (hg.1 a).1) (card_pos.mpr (hg.1 a).2.1) mp (mem_filter.mp ha).2
  rw [sum_const,nsmul_eq_mul,← mul_sum] at u
  have w := (sum_le_sum_of_subset_of_nonneg (subset_univ J) (by intros; positivity)).trans v
  have z := (mul_le_mul_of_nonneg_right size
    (by positivity : 0 ≤ m * Real.sqrt (Real.logb 2 m))).trans u
  unfold m at z
  linarith

end ComparisonTree
