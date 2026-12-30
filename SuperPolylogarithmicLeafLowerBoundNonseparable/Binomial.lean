/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic.IntervalCases
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Families
public import Mathlib.Tactic.Positivity

/-! # Binomial and private-group estimates for the cone bounds -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Squaring the central coefficient removes the square root from the induction. -/
theorem central_sq (n : ℕ) : (2*n+1) * n.centralBinom^2 ≤ (2^(2*n))^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    rw [show 2*(n+1)=2*n+2 by ring,pow_add]
    calc
      _ = (2*n+2+1)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (2*n+2+1)*(2*(2*n+1)*n.centralBinom)^2 := by rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ (n+1)^2 * 16 * ((2*n+1)*n.centralBinom^2) := by
        nlinarith only [show 0 ≤ 4*(2*n+1)*n.centralBinom^2 by omega]
      _ ≤ (n+1)^2 * 16 * (2^(2*n))^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem choose_sq (s b : ℕ) : s * (s.choose b)^2 ≤ (2^s)^2 := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n, s = 2*n ∨ s = 2*n+1 := ⟨s/2,by omega⟩
  · exact le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left
      (Nat.choose_le_centralBinom b n) 2)) (central_sq n)
  · have h : (2*n+1).choose b ≤ n.centralBinom * 2 := by
      cases b with
      | zero =>
        rw [Nat.choose_zero_right]; have := Nat.centralBinom_pos n; omega
      | succ b =>
        rw [Nat.choose_succ_succ,mul_two]
        exact Nat.add_le_add (Nat.choose_le_centralBinom ..) (Nat.choose_le_centralBinom ..)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    rw [mul_pow,← mul_assoc,pow_succ (2:ℕ) (2*n),mul_pow]
    exact Nat.mul_le_mul_right _ (central_sq n)

theorem half_choose (s b : ℕ) (hs : 2 ≤ s) (hb : b ≤ s) :
    s.choose b ≤ 2^(s-1) := by
  by_cases h : 4 ≤ s
  · have e := choose_sq s b
    have u : 2^s = 2^(s-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [u] at e
    by_contra he
    have h' := Nat.mul_le_mul_right ((s.choose b)^2) h
    have lt : (2^(s-1))^2 < (s.choose b)^2 := by
      rw [sq,sq]; exact Nat.mul_self_lt_mul_self (lt_of_not_ge he)
    nlinarith
  · have : s = 2 ∨ s = 3 := by omega
    rcases this with rfl|rfl <;> interval_cases b <;> decide

theorem private_sq (q : ℕ) (h : 1 ≤ q) : 4*q^2 ≤ 9*2^(q-1) := by
  by_cases e : q < 3
  · interval_cases q <;> decide
  push Not at e
  induction q, e using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have i := ih (by omega)
    rw [Nat.succ_sub_one,show 2^q = 2^(q-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    nlinarith

theorem cone_ineq (s b q : ℕ) (hs : 2 ≤ s) (hb : b ≤ s) (hq : 1 ≤ q) :
    (q : ℝ)^2 * s.choose b ≤ (9/2:ℝ) * (2^(q-1)*2^(s-2)) := by
  have h := Nat.mul_le_mul (private_sq q hq) (half_choose s b hs hb)
  rw [show s-1 = s-2+1 by omega,pow_succ (2:ℕ) (s-2)] at h
  have hi : 4*(q:ℝ)^2 * s.choose b ≤ 9*2^(q-1)*(2^(s-2)*2) := by exact_mod_cast h
  linarith

end ComparisonTree
