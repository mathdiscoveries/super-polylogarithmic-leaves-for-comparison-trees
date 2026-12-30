/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.Ring

/-!
# Realizing the functions used in the cone witnesses

Coordinate selectors pass the winning coordinate to a continuation. This
lets comparisons implement the clipping and positive part in a gate.
The construction here imposes no size bound.
-/

@[expose] public noncomputable section

namespace ComparisonTree.Sanity

variable {d : ℕ}

/-- Existence of a tree for an intermediate expression, without a continuity condition. -/
def Realized (f : (Fin d → ℝ) → ℝ) : Prop := ∃ T : CTree d, T.eval = f

theorem branch (i j : Fin d) {f g : (Fin d → ℝ) → ℝ}
    (hf : Realized f) (hg : Realized g) :
    Realized (fun x => if x i < x j then f x else g x) := by
  by_cases h : i = j
  · simpa [h] using hg
  obtain ⟨l, rfl⟩ := hf
  obtain ⟨r, rfl⟩ := hg
  exact ⟨.node i j h l r, rfl⟩

/-- Graft the second tree at each leaf of the first. -/
theorem realized_add {f g : (Fin d → ℝ) → ℝ} (hf : Realized f) (hg : Realized g) :
    Realized (fun x => f x + g x) := by
  obtain ⟨l, rfl⟩ := hf
  obtain ⟨r, rfl⟩ := hg
  induction l with
  | node i j _ _ _ hl hr =>
    simpa only [CTree.eval, ite_add] using branch i j hl hr
  | leaf w b =>
    induction r with
    | node i j _ _ _ hl hr =>
      simpa only [CTree.eval, add_ite] using branch i j hl hr
    | leaf v c =>
      refine ⟨.leaf (w + v) (b + c), ?_⟩
      funext x
      simp only [CTree.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring

/-- A coordinate chosen by comparisons can be passed to any tree continuation
that is available separately for each coordinate. -/
def Selector (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k : ℝ → (Fin d → ℝ) → ℝ, (∀ i, Realized (fun x => k (x i) x)) →
    Realized (fun x => k (f x) x)

theorem select_coord (i : Fin d) : Selector (fun x => x i) := fun _ hk => hk i

theorem select_min {f g : (Fin d → ℝ) → ℝ} (hf : Selector f) (hg : Selector g) :
    Selector (fun x => min (f x) (g x)) := by
  intro k hk
  apply hf (fun v x => k (min v (g x)) x)
  intro i
  apply hg (fun w x => k (min (x i) w) x)
  intro j
  convert branch i j (hk i) (hk j) using 1
  funext x
  split
  · next h => rw [min_eq_left h.le]
  · next h => rw [min_eq_right (le_of_not_gt h)]

theorem select_max {f g : (Fin d → ℝ) → ℝ} (hf : Selector f) (hg : Selector g) :
    Selector (fun x => max (f x) (g x)) := by
  intro k hk
  apply hf (fun v x => k (max v (g x)) x)
  intro i
  apply hg (fun w x => k (max (x i) w) x)
  intro j
  convert branch i j (hk j) (hk i) using 1
  funext x
  split
  · next h => rw [max_eq_right h.le]
  · next h => rw [max_eq_left (le_of_not_gt h)]

theorem select_inf (s : Finset (Fin d)) (hs : s.Nonempty) :
    Selector (fun x => s.inf' hs x) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · simp only [Finset.inf'_insert h]
      exact select_min (select_coord i) (ih h)
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst s
      exact select_coord i

theorem select_sup (s : Finset (Fin d)) (hs : s.Nonempty) :
    Selector (fun x => s.sup' hs x) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · simp only [Finset.sup'_insert h]
      exact select_max (select_coord i) (ih h)
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      subst s
      exact select_coord i

theorem realized_sum {ι : Type} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ)
    (h : ∀ i, Realized (f i)) : Realized (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.leaf 0 0, by funext x; simp [CTree.eval]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact realized_add (h i) ih

theorem realized_clip {f g : (Fin d → ℝ) → ℝ} (hf : Selector f) (hg : Selector g) :
    Realized (fun x => max 0 (f x - g x)) := by
  apply hf (fun v x => max 0 (v - g x))
  intro i
  apply hg (fun w x => max 0 (x i - w))
  intro j
  have hz : Realized (fun _ : Fin d → ℝ => (0 : ℝ)) :=
    ⟨.leaf 0 0, by funext x; simp [CTree.eval]⟩
  have hd : Realized (fun x => x i - x j) := by
    refine ⟨.leaf (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)) 0, ?_⟩
    funext x
    simp [CTree.eval, sub_mul, Finset.sum_sub_distrib, ite_mul]
  convert branch i j hz hd using 1
  funext x
  split
  · next h => exact max_eq_left (sub_nonpos.mpr h.le)
  · next h => exact max_eq_right (sub_nonneg.mpr (le_of_not_gt h))

variable {t N : ℕ} {A B Y : Fin N → Finset (Fin d)}

theorem realized_gated (hg : DisjointGates t A B Y) : Realized (gated t A B Y hg) := by
  unfold gated
  refine realized_sum _ (fun a x => ∑ y ∈ Y a, max 0
    (min (x y) ((A a).inf' (hg.1 a).1 x) - (B a).sup' (hg.1 a).2.1 x)) ?_
  intro a
  refine realized_sum _ (fun y x => max 0
    (min (x y) ((A a).inf' (hg.1 a).1 x) - (B a).sup' (hg.1 a).2.1 x)) ?_
  intro y
  exact realized_clip (select_min (select_coord y) (select_inf _ _)) (select_sup _ _)

theorem continuous_gated (hg : DisjointGates t A B Y) : Continuous (gated t A B Y hg) := by
  unfold gated
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun y _ => ?_
  have hi := Continuous.finset_inf'_apply (f := fun i (x : Fin d → ℝ) => x i)
    (hg.1 a).1 (fun i _ => continuous_apply i)
  have hs := Continuous.finset_sup'_apply (f := fun i (x : Fin d → ℝ) => x i)
    (hg.1 a).2.1 (fun i _ => continuous_apply i)
  exact continuous_const.max (((continuous_apply y).min hi).sub hs)

end ComparisonTree.Sanity
