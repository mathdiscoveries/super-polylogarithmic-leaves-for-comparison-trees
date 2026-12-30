/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Continuous comparison trees

Coordinates are numbered from zero. Trees are syntactic objects, with continuity
imposed on the resulting function. Additive blocks and graph components are
defined independently. The hub coordinates in the cone model are the first
`t` coordinates.
-/

@[expose] public noncomputable section

namespace ComparisonTree

/-- A finite ordered full binary tree with distinct test indices and affine leaves. -/
inductive CTree (d : ℕ) where
  | leaf (w : Fin d → ℝ) (b : ℝ)
  | node (i j : Fin d) (hne : i ≠ j) (left right : CTree d)

/-- Total number of leaves, including leaves reached by no input. -/
def CTree.leaves {d : ℕ} : CTree d → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ l r => l.leaves + r.leaves

/-- Strict comparisons route ties right. The selected leaf evaluates its affine form. -/
def CTree.eval {d : ℕ} : CTree d → (Fin d → ℝ) → ℝ
  | .leaf w b, x => (∑ i, w i * x i) + b
  | .node i j _ l r, x => if x i < x j then l.eval x else r.eval x

/-- Splitting over two nonempty complementary blocks, with arbitrary summands. -/
def Separable {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ A : Finset (Fin d), A.Nonempty ∧ Aᶜ.Nonempty ∧
    ∃ (g : (↥A → ℝ) → ℝ) (h : (↥(Aᶜ) → ℝ) → ℝ),
      ∀ x, f x = g (fun i => x i.val) + h (fun i => x i.val)

/-- Largest size of a partition admitting an additive representation.
The fibres of the surjection are its nonempty blocks. -/
def blockCount {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℕ :=
  sSup {c : ℕ | 1 ≤ c ∧ c ≤ d ∧
    ∃ b : Fin d → Fin c, Function.Surjective b ∧
    ∃ g : ∀ r : Fin c, ({i : Fin d // b i = r} → ℝ) → ℝ,
      ∀ x, f x = ∑ r, g r (fun i => x i.val)}

/-- Normalized values on the Boolean cube. -/
def cube {d : ℕ} (f : (Fin d → ℝ) → ℝ) (S : Finset (Fin d)) : ℝ :=
  f (fun i => if i ∈ S then 1 else 0) - f 0

/-- The discrete second difference with the sign used for convex functions. -/
def kink {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i j : Fin d) (S : Finset (Fin d)) : ℝ :=
  cube f (insert i S) + cube f (insert j S) - cube f S - cube f (insert i (insert j S))

/-- Distinct coordinates interact if a kink is nonzero on some set omitting both. -/
def interactionGraph {d : ℕ} (f : (Fin d → ℝ) → ℝ) : SimpleGraph (Fin d) :=
  SimpleGraph.fromRel fun i j => ∃ S, i ∉ S ∧ j ∉ S ∧ kink f i j S ≠ 0

/-- Minimum leaf count among continuous nonseparable trees subject to `P`.
Use the constant true predicate for the unrestricted minimum. -/
def leastLeaves (d : ℕ) (P : ((Fin d → ℝ) → ℝ) → Prop) : ℕ :=
  sInf {n : ℕ | ∃ T : CTree d, Continuous T.eval ∧ ¬ Separable T.eval ∧ P T.eval ∧ T.leaves = n}

/-- Total absolute successive difference along the coordinate path. -/
def pathVariation {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, if h : i.val + 1 < d then |x i - x ⟨i.val + 1, h⟩| else 0

/-- Nonempty disjoint hub pairs, mutually exclusive strict gates and a partition
of all private coordinates into nonempty groups. The gate test compares every
coordinate in `A a` with every coordinate in `B a`. -/
def DisjointGates {d N : ℕ} (t : ℕ) (A B Y : Fin N → Finset (Fin d)) : Prop :=
  (∀ a, (A a).Nonempty ∧ (B a).Nonempty ∧ Disjoint (A a) (B a) ∧
    (∀ i ∈ A a ∪ B a, i.val < t) ∧ (Y a).Nonempty) ∧
  (∀ i : Fin d, (t ≤ i.val ↔ ∃ a, i ∈ Y a)) ∧
  (∀ a b, a ≠ b → Disjoint (Y a) (Y b)) ∧
  ∀ a b, a ≠ b → ∀ x : Fin d → ℝ,
    (∀ i ∈ A a, ∀ j ∈ B a, x j < x i) → ¬ (∀ i ∈ A b, ∀ j ∈ B b, x j < x i)

/-- Sum of the positive parts of the clipped private coordinates minus the
corresponding lower hub maxima. The gate assumptions supply both extrema. -/
def gated {d N : ℕ} (t : ℕ) (A B Y : Fin N → Finset (Fin d))
    (h : DisjointGates t A B Y) (x : Fin d → ℝ) : ℝ :=
  ∑ a, ∑ y ∈ Y a, max 0
    (min (x y) ((A a).inf' (h.1 a).1 x) - (B a).sup' (h.1 a).2.1 x)

end ComparisonTree
