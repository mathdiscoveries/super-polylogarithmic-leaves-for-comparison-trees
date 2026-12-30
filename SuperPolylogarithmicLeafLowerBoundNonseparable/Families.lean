/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The two-families inequality by deletion of a first element -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

variable {N : ℕ}

/-- Reciprocal binomial weight of a pair of sizes. -/
def mass (a b : ℕ) : ℝ := 1 / ((a+b).choose b : ℝ)

theorem mass_step (a b : ℕ) :
    (a+1 : ℝ) * mass a b = (a+1+b : ℝ)*mass (a+1) b := by
  have e := Nat.choose_mul_succ_eq (a+b) b
  rw [show a+b+1=a+1+b by omega,show a+1+b-b=a+1 by omega] at e
  have he : ((a+b).choose b : ℝ) * (a+1+b) = ((a+1+b).choose b : ℝ) * (a+1) := by
    exact_mod_cast e
  have p : ((a+b).choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : b ≤ a+b)).ne'
  have q : ((a+1+b).choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : b ≤ a+1+b)).ne'
  unfold mass
  field_simp
  linarith

theorem mass_average (A B V : Finset (Fin d)) (ha : A.Nonempty)
    (hd : Disjoint A B) (hs : A ∪ B ⊆ V) :
    (∑ i ∈ V, if i ∉ B then mass (A.erase i).card B.card else 0) =
      V.card * mass A.card B.card := by
  let f := fun i => if i ∉ B then mass (A.erase i).card B.card else 0
  have s1 : ∑ i ∈ A, f i = (A.card + B.card : ℝ) * mass A.card B.card := by
    have e : ∑ i ∈ A, f i = ∑ _i ∈ A, mass (A.card - 1) B.card := by
      exact sum_congr rfl fun i hi => by simp [f,disjoint_left.mp hd hi,card_erase_of_mem hi]
    rw [e,sum_const,nsmul_eq_mul]
    have pos := card_pos.mpr ha
    generalize A.card = n at *
    cases n with
    | zero => omega
    | succ n => simpa using mass_step n B.card
  have s2 : ∑ i ∈ B, f i = 0 := sum_eq_zero fun i hi => by simp [f,hi]
  have s3 : ∑ i ∈ V \ (A ∪ B), f i = ∑ _i ∈ V \ (A ∪ B), mass A.card B.card := by
    refine sum_congr rfl fun i hi => ?_
    have h := (mem_sdiff.mp hi).2
    simp at h
    simp [f,h,erase_eq_of_notMem]
  have eq := sum_sdiff hs (f := f)
  rw [s3,sum_union hd,s1,s2,sum_const,nsmul_eq_mul] at eq
  have ce : ((V \ (A ∪ B)).card : ℝ) + (A.card + B.card : ℝ) = V.card := by
    exact_mod_cast (show (V \ (A ∪ B)).card + (A.card + B.card) = V.card by
      rw [← card_union_of_disjoint hd,card_sdiff_add_card_eq_card hs])
  change ∑ i ∈ V,f i = _
  rw [← eq,add_zero,← add_mul,ce]

theorem two_families (V : Finset (Fin d)) (I : Finset (Fin N))
    (A B : Fin N → Finset (Fin d))
    (hs : ∀ a ∈ I, A a ∪ B a ⊆ V) (hd : ∀ a ∈ I, Disjoint (A a) (B a))
    (h : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ Disjoint (A a) (B b)) :
    ∑ a ∈ I, mass (A a).card (B a).card ≤ 1 := by
  induction V using Finset.strongInductionOn generalizing I A with
  | _ V ih =>
    by_cases he : I.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp he]
    by_cases ha : ∀ a ∈ I, (A a).Nonempty
    swap
    · push Not at ha
      obtain ⟨a,ea,na⟩ := ha
      have e := na
      have eq : I = {a} := by
        ext b
        simp only [mem_singleton]
        exact ⟨fun eb => Classical.byContradiction fun ne =>
          h a ea b eb (Ne.symm ne) (by simp [e]),by rintro rfl; exact ea⟩
      simp [eq,e,mass]
    obtain ⟨a,ea⟩ := he
    have vp : V.Nonempty := (ha a ea).mono (subset_union_left.trans (hs a ea))
    have step (i) (hi : i ∈ V) :
        (∑ a ∈ I, if i ∉ B a then mass ((A a).erase i).card (B a).card else 0) ≤ 1 := by
      rw [← sum_filter]
      apply ih (V.erase i) (erase_ssubset hi) _ (fun a => (A a).erase i)
      · intro b hb j hj
        obtain ⟨eb,nb⟩ := mem_filter.mp hb
        rcases mem_union.mp hj with hj|hj
        · exact mem_erase.mpr ⟨(mem_erase.mp hj).1,hs b eb (mem_union_left _ (mem_erase.mp hj).2)⟩
        · exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs b eb (mem_union_right _ hj)⟩
      · exact fun b hb => (hd b (mem_filter.mp hb).1).mono_left (erase_subset ..)
      · intro b hb c hc ne dis
        apply h b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 ne
        exact disjoint_left.mpr fun j hj hk => disjoint_left.mp dis
          (mem_erase.mpr ⟨by rintro rfl; exact (mem_filter.mp hc).2 hk,hj⟩) hk
    have bound := sum_le_sum step
    rw [sum_comm,sum_const,nsmul_eq_mul,mul_one] at bound
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < V.card by exact_mod_cast card_pos.mpr vp)
    rw [mul_one,mul_sum]
    exact le_trans (le_of_eq (sum_congr rfl fun b eb =>
      (mass_average _ _ _ (ha b eb) (hd b eb) (hs b eb)).symm)) bound

theorem gate_mass {t : ℕ} {A B Y : Fin N → Finset (Fin d)} (hg : DisjointGates t A B Y) :
    ∑ a, mass (A a).card (B a).card ≤ 1 := by
  refine two_families univ univ A B (fun _ _ => subset_univ _) (fun a _ => (hg.1 a).2.2.1) ?_
  intro a _ b _ ne dis
  let x := fun i => if i ∈ A a then (2:ℝ) else if i ∈ B b then 0 else 1
  apply hg.2.2.2 a b ne x
  · intro i hi j hj
    simp [x,hi,disjoint_right.mp (hg.1 a).2.2.1 hj]
    split <;> norm_num
  · intro i hi j hj
    simp [x,hj,disjoint_right.mp dis hj,disjoint_left.mp (hg.1 b).2.2.1 hi]
    split <;> norm_num

end ComparisonTree
