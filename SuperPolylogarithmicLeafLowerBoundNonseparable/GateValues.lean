/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Minimal

/-! # Additivity on a common path and the gated Boolean values -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open Filter Topology
open scoped Classical

theorem trace_add {T : CTree d} {x y : Fin d → ℝ} (h : trace T x = trace T y) :
    trace T (x+y) = trace T x := by
  induction T with
  | leaf => rfl
  | node i j _ l r hl hr =>
    simp only [trace,Pi.add_apply] at h ⊢
    split_ifs at h ⊢ <;> simp_all <;> linarith

theorem refine_trace (T : CTree d) (x p : Fin d → ℝ)
    (hp : ∀ i j, x i ≤ x j → p i ≤ p j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, trace T (fun i => p i + t*x i) = trace T x := by
  filter_upwards [refine_order p x] with t ht
  apply trace_order
  intro i j
  rw [ht]
  constructor
  · rintro (hij|⟨_,hij⟩)
    · exact lt_of_not_ge fun hji => hij.not_ge (hp j i hji)
    · exact hij
  · intro hij
    exact (hp i j hij.le).lt_or_eq.imp_right fun u => ⟨u,hij⟩

theorem common_add {T : CTree d} (hc : Continuous T.eval)
    {x y p q : Fin d → ℝ} (e : trace T x = trace T y)
    (hp : ∀ i j, x i ≤ x j → p i ≤ p j) (hq : ∀ i j, y i ≤ y j → q i ≤ q j) :
    T.eval (p+q) + T.eval 0 = T.eval p + T.eval q := by
  obtain ⟨t,ht,hu,hv⟩ := ((refine_trace T x p hp).and
    ((refine_trace T y q hq).and (refine_order (p+q) (x+y)))).exists
  let z := (fun i => p i + t*x i) + (fun i => q i + t*y i)
  have eq : trace T z = trace T x := (trace_add (ht.trans (e.trans hu.symm))).trans ht
  have hz : ∀ i j, z i ≤ z j → (p+q) i ≤ (p+q) j := by
    intro i j hij
    by_contra! h
    have a := (hv j i).mpr (.inl h)
    simp only [z,Pi.add_apply] at hij a
    linarith
  rw [eval_weak hc z _ hz,eval_weak hc x 0 (by simp),eval_weak hc x _ hp,
    eval_weak hc y _ hq,label_eq eq,label_eq e]
  simp only [Pi.zero_apply,Pi.add_apply,mul_add,mul_zero,sum_const_zero,sum_add_distrib]
  ring

variable {N t : ℕ} {A B Y : Fin N → Finset (Fin d)}

/-- Coordinates strictly below the private index range. -/
def hubs (d t : ℕ) := (univ : Finset (Fin d)).filter fun i => i.val < t

theorem hub_private (hg : DisjointGates t A B Y) (a : Fin N) :
    Disjoint (hubs d t) (Y a) := by
  exact disjoint_right.mpr fun i hi e => (mem_filter.mp e).2.not_ge
    (hg.2.1 i |>.mpr ⟨a,hi⟩)

theorem hubA (hg : DisjointGates t A B Y) (a : Fin N) : A a ⊆ hubs d t := by
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(hg.1 a).2.2.2.1 i (mem_union_left _ hi)⟩

theorem hubB (hg : DisjointGates t A B Y) (a : Fin N) : B a ⊆ hubs d t := by
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(hg.1 a).2.2.2.1 i (mem_union_right _ hi)⟩

theorem gate_zeros (hg : DisjointGates t A B Y) {x : Fin d → ℝ}
    (h : ∀ a, ∀ y ∈ Y a, ∃ j ∈ B a, x y ≤ x j ∨ ∃ i ∈ A a, x i ≤ x j) :
    gated t A B Y hg x = 0 := by
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro y hy
  obtain ⟨j,hj,hj'⟩ := h a y hy
  apply max_eq_left
  apply sub_nonpos.mpr
  apply le_trans _ (le_sup' x hj)
  rcases hj' with he|⟨i,hi,he⟩
  · exact (min_le_left ..).trans he
  · exact (min_le_right ..).trans ((inf'_le x hi).trans he)

theorem gate_count (hg : DisjointGates t A B Y) (a : Fin N)
    {P : Finset (Fin d)} (hp : P ⊆ Y a) {x : Fin d → ℝ} (c : ℝ)
    (hu : ∀ i ∈ A a, x i = c+1) (hl : ∀ j ∈ B a, x j = c)
    (hy : ∀ b, ∀ y ∈ Y b, (y ∈ P → x y = c+1) ∧ (y ∉ P → x y ≤ c)) :
    gated t A B Y hg x = P.card := by
  have top : (A a).inf' (hg.1 a).1 x = c + 1 := by
    obtain ⟨i,hi⟩ := (hg.1 a).1
    exact le_antisymm ((inf'_le x hi).trans_eq (hu i hi)) (le_inf' _ _ fun j hj => (hu j hj).ge)
  have bot : (B a).sup' (hg.1 a).2.1 x = c := by
    obtain ⟨i,hi⟩ := (hg.1 a).2.1
    exact le_antisymm (sup'_le _ _ fun j hj => (hl j hj).le) ((hl i hi).symm.trans_le (le_sup' x hi))
  unfold gated
  rw [sum_eq_single a]
  · have eq : (Y a).filter (fun i => i ∈ P) = P := by
      ext i; simp; grind
    have hsum : (P.card : ℝ) = ∑ i ∈ Y a, if i ∈ P then (1:ℝ) else 0 := by
      rw [← sum_filter,eq]; simp
    rw [top,bot,hsum]
    refine sum_congr rfl fun y h => ?_
    by_cases e : y ∈ P
    · simp [e,(hy a y h).1 e]
    · rw [if_neg e,max_eq_left (sub_nonpos.mpr ((min_le_left ..).trans ((hy a y h).2 e)))]
  · intro b _ ne
    have off := hg.2.2.2 a b ne.symm x (by
      intro i hi j hj; rw [hu i hi,hl j hj]; linarith)
    push Not at off
    obtain ⟨i,hi,j,hj,hij⟩ := off
    exact sum_eq_zero fun y _ => max_eq_left (sub_nonpos.mpr ((min_le_right ..).trans
      ((inf'_le x hi).trans (hij.trans (le_sup' x hj)))))
  · simp

end ComparisonTree
