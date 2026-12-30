/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-! # Partitions into independent summands -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Partition sizes admitted in the definition of the block count. -/
def sizes (f : (Fin d → ℝ) → ℝ) : Set ℕ :=
  {c | 1 ≤ c ∧ c ≤ d ∧
    ∃ b : Fin d → Fin c, Function.Surjective b ∧
    ∃ g : ∀ r : Fin c, ({i : Fin d // b i = r} → ℝ) → ℝ,
      ∀ x, f x = ∑ r, g r (fun i => x i.val)}

theorem size_of_local {c : ℕ} (hc : 1 ≤ c) (b : Fin d → Fin c)
    (hb : Function.Surjective b) (g : Fin c → (Fin d → ℝ) → ℝ)
    (hl : ∀ r x y, (∀ i, b i = r → x i = y i) → g r x = g r y)
    (f : (Fin d → ℝ) → ℝ) (he : ∀ x, f x = ∑ r, g r x) : c ∈ sizes f := by
  refine ⟨hc, by simpa using Fintype.card_le_of_surjective b hb, b, hb,
    fun r z => g r (fun i => if h : b i = r then z ⟨i,h⟩ else 0), ?_⟩
  intro x
  rw [he]
  exact sum_congr rfl fun r _ => hl r _ _ fun i hi => by simp [hi]

theorem sep_of_local (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d))
    (ha : A.Nonempty) (hb : Aᶜ.Nonempty) (g h : (Fin d → ℝ) → ℝ)
    (hg : ∀ x y, (∀ i ∈ A, x i = y i) → g x = g y)
    (hh : ∀ x y, (∀ i ∈ Aᶜ, x i = y i) → h x = h y)
    (he : ∀ x, f x = g x + h x) : Separable f := by
  refine ⟨A,ha,hb,fun z => g (fun i => if u : i ∈ A then z ⟨i,u⟩ else 0),
    fun z => h (fun i => if u : i ∈ Aᶜ then z ⟨i,u⟩ else 0), ?_⟩
  intro x
  rw [he]
  exact congrArg₂ (· + ·) (hg _ _ fun i hi => by simp [hi]) (hh _ _ fun i hi => by simp [hi])

variable {f : (Fin d → ℝ) → ℝ}

theorem sep_two (hs : Separable f) : 2 ∈ sizes f := by
  obtain ⟨A, ⟨i,hi⟩, ⟨j,hj⟩, g,h,he⟩ := hs
  let b : Fin d → Fin 2 := fun k => if k ∈ A then 0 else 1
  refine size_of_local (by decide : 1 ≤ 2) b ?_
    (fun r x => if r = 0 then g (fun i => x i.val) else h (fun i => x i.val)) ?_ f ?_
  · intro r
    fin_cases r
    · exact ⟨i, by simp [b,hi]⟩
    · exact ⟨j, by simp [b,mem_compl.mp hj]⟩
  · intro r x y hxy
    split
    · next hr =>
      apply congrArg g
      funext k
      exact hxy k.val (by simp [b,k.property,hr])
    · next hr =>
      apply congrArg h
      funext k
      have e : r = 1 := by fin_cases r <;> simp_all
      exact hxy k.val (by simp [b,mem_compl.mp k.property,e])
  · intro x
    simpa [Fin.sum_univ_two] using he x

theorem sep_of_size {c : ℕ} (hc : 2 ≤ c) (hs : c ∈ sizes f) : Separable f := by
  obtain ⟨_,_,b,hb,g,he⟩ := hs
  let r : Fin c := ⟨0,by omega⟩
  obtain ⟨i,hi⟩ := hb r
  obtain ⟨j,hj⟩ := hb ⟨1,by omega⟩
  let A := univ.filter fun k => b k = r
  refine sep_of_local f A ⟨i,by simp [A,hi]⟩ ⟨j,by simp [A,hj,r,Fin.ext_iff]⟩
    (fun x => g r (fun k => x k.val))
    (fun x => ∑ s ∈ univ.erase r, g s (fun k => x k.val)) ?_ ?_ ?_
  · intro x y h
    exact congrArg (g r) (funext fun k => h k.val (by simp [A,k.property]))
  · intro x y h
    refine sum_congr rfl fun s hs => congrArg (g s) (funext fun k => h k.val ?_)
    simp [A,k.property,(mem_erase.mp hs).1]
  · intro x
    rw [he]
    exact (add_sum_erase univ (fun s => g s (fun k => x k.val)) (mem_univ r)).symm

theorem one_size (hd : 1 ≤ d) (f : (Fin d → ℝ) → ℝ) : 1 ∈ sizes f := by
  refine size_of_local le_rfl (fun _ => (0 : Fin 1)) (fun _ => ⟨⟨0,hd⟩,Subsingleton.elim ..⟩)
    (fun _ => f) (fun _ x y h => congrArg f (funext fun i => h i (Subsingleton.elim ..)))
    f (by simp)

theorem sizes_bdd (f : (Fin d → ℝ) → ℝ) : BddAbove (sizes f) :=
  ⟨d,fun _ h => h.2.1⟩

/-- For arbitrary functions in dimension at least two the binary splitting
criterion agrees with the definition by the largest number of blocks. -/
theorem nonseparable_iff_one_block (d : ℕ) (hd : 2 ≤ d) (f : (Fin d → ℝ) → ℝ) :
    ¬ Separable f ↔ blockCount f = 1 := by
  constructor
  · intro h
    exact IsGreatest.csSup_eq (s := sizes f) ⟨one_size (by omega) f, fun c hc =>
      le_of_not_gt fun he => h (sep_of_size he hc)⟩
  · intro e h
    have a : 2 ≤ blockCount f := le_csSup (sizes_bdd f) (sep_two h)
    omega

end ComparisonTree
