/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Affine forms on ordered inputs and Boolean marginals -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

open Filter Topology

/-- A trace records all branch choices, so distinct leaves have distinct traces. -/
def trace (T : CTree d) (x : Fin d → ℝ) : List Bool :=
  match T with
  | .leaf _ _ => []
  | .node i j _ l r => if x i < x j then true :: trace l x else false :: trace r x

/-- The affine label selected by an input. -/
def label (T : CTree d) (x : Fin d → ℝ) : (Fin d → ℝ) × ℝ :=
  match T with
  | .leaf w b => (w,b)
  | .node i j _ l r => if x i < x j then label l x else label r x

theorem label_eq {T : CTree d} {x y : Fin d → ℝ} (h : trace T x = trace T y) :
    label T x = label T y := by
  induction T with
  | leaf => rfl
  | node i j _ l r hl hr =>
    simp only [trace,label] at *
    split <;> split <;> simp_all

theorem eval_label (T : CTree d) (x : Fin d → ℝ) :
    T.eval x = (∑ i, (label T x).1 i * x i) + (label T x).2 := by
  induction T with
  | leaf => rfl
  | node => simp only [CTree.eval,label]; split <;> assumption

/-- Lexicographic refinement by a small positive perturbation. -/
theorem refine_order (x y : Fin d → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j,
      x i + t * y i < x j + t * y j ↔ x i < x j ∨ x i = x j ∧ y i < y j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have step (a b : Fin d) (h : x a < x b) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, x a + t * y a < x b + t * y b := by
    have u (k : Fin d) : ContinuousWithinAt (fun t : ℝ => x k + t * y k) (Set.Ioi 0) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
    exact (u a).tendsto.eventually_lt (u b).tendsto (by simpa using h)
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · filter_upwards [step i j h] with t ht using iff_of_true ht (.inl h)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [h,mul_lt_mul_iff_right₀ (show 0 < t from ht)]
  · filter_upwards [step j i h] with t ht
    exact iff_of_false ht.not_gt (by simp [h.not_gt,h.ne'])

theorem trace_order (T : CTree d) {x y : Fin d → ℝ}
    (h : ∀ i j, x i < x j ↔ y i < y j) : trace T x = trace T y := by
  induction T with
  | leaf => rfl
  | node i j _ l r hl hr => simp only [trace,h,hl,hr]

/-- A continuous output agrees with its selected form at every weakly
order-preserving image of the input, including boundary points. -/
theorem eval_weak {T : CTree d} (hc : Continuous T.eval) (x y : Fin d → ℝ)
    (h : ∀ i j, x i ≤ x j → y i ≤ y j) :
    T.eval y = (∑ i, (label T x).1 i * y i) + (label T x).2 := by
  let z : ℝ → Fin d → ℝ := fun t i => y i + t * x i
  have hz : Continuous z := continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
  let g := fun v : Fin d → ℝ => (∑ i, (label T x).1 i * v i) + (label T x).2
  have hg : Continuous g :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).add continuous_const
  have e : (T.eval ∘ z) =ᶠ[𝓝[>] 0] (g ∘ z) := by
    filter_upwards [refine_order y x] with t ht
    have u : trace T (z t) = trace T x := by
      apply trace_order
      intro i j
      rw [show z t i < z t j ↔ _ from ht i j]
      constructor
      · rintro (hij|⟨_,hij⟩)
        · exact lt_of_not_ge fun hji => hij.not_ge (h j i hji)
        · exact hij
      · intro hij
        exact (h i j hij.le).lt_or_eq.imp_right fun u => ⟨u,hij⟩
    simp only [Function.comp_apply,eval_label T (z t),label_eq u,g]
  have eq := tendsto_nhds_unique_of_eventuallyEq
    ((hc.comp hz).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    ((hg.comp hz).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto e
  have hz0 : z 0 = y := by funext i; simp [z]
  simpa only [Function.comp_apply,hz0] using eq

/-- Indicator vector in the ambient space. -/
def bit (S : Finset (Fin d)) (i : Fin d) : ℝ := if i ∈ S then 1 else 0

theorem cube_upper {T : CTree d} (hc : Continuous T.eval) (x : Fin d → ℝ)
    (S : Finset (Fin d)) (h : ∀ i ∈ S, ∀ j, x i ≤ x j → j ∈ S) :
    cube T.eval S = ∑ i ∈ S, (label T x).1 i := by
  have hb : ∀ i j, x i ≤ x j → bit S i ≤ bit S j := by
    intro i j hij
    by_cases hi : i ∈ S
    · simp [bit,hi,h i hi j hij]
    · simp [bit,hi]; split <;> simp
  change T.eval (bit S) - T.eval 0 = _
  rw [eval_weak hc x _ hb,eval_weak hc x 0 (by simp)]
  simp [bit,mul_ite]

/-- Slope read from two nested indicator vectors. -/
def marginal (f : (Fin d → ℝ) → ℝ) (i : Fin d) (S : Finset (Fin d)) :=
  cube f (insert i S) - cube f S

theorem label_marginal {T : CTree d} (hc : Continuous T.eval) (x : Fin d → ℝ)
    (i : Fin d) (S : Finset (Fin d))
    (hs : ∀ j, j ∈ S ↔ x i < x j) (hu : ∀ j, x j = x i → j = i) :
    (label T x).1 i = marginal T.eval i S := by
  have hi : i ∉ S := by simp [hs]
  unfold marginal
  rw [cube_upper hc x _ ?_,cube_upper hc x _ ?_,sum_insert hi,add_sub_cancel_right]
  all_goals
    intro a ha b hab
    simp only [mem_insert,hs] at *
    first
    | exact lt_of_lt_of_le ha hab
    | rcases ha with rfl | ha
      · exact hab.eq_or_lt.imp_left fun e => hu b e.symm
      · exact Or.inr (ha.trans_le hab)

end ComparisonTree
