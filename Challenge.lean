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
# Statements on the leaf complexity of continuous comparison trees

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

/-- Theorem 1. Every continuous tree computing a nonseparable function obeys
the explicit lower bound, starting at dimension two. -/
theorem lambda_superpolylog (d : ℕ) (hd : 2 ≤ d) (T : CTree d)
    (hc : Continuous T.eval) (hns : ¬ Separable T.eval) :
    (1 / 8 : ℝ) * d * (Real.logb 2 d) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 d)) ≤ T.leaves := by
  sorry

/-- Theorem 1. For every fixed positive real exponent the ratio of the
unrestricted minimum to dimension times that power of the binary logarithm
tends to positive infinity. -/
theorem lambda_omega (k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun d : ℕ =>
      (leastLeaves d (fun _ => True) : ℝ) / ((d : ℝ) * (Real.logb 2 d) ^ k))
      Filter.atTop Filter.atTop := by
  sorry

/-- The interaction components count additive blocks for every continuous
tree. Nonseparability is equivalent to connectedness. -/
theorem components_blocks (d : ℕ) (hd : 2 ≤ d) (T : CTree d)
    (hc : Continuous T.eval) :
    blockCount T.eval = Nat.card (interactionGraph T.eval).ConnectedComponent ∧
    (¬ Separable T.eval ↔ (interactionGraph T.eval).Connected) ∧
    (¬ Separable T.eval ↔ blockCount T.eval = 1) := by
  sorry

/-- Theorem 2(1). Component and block versions of the exponential lower
bound for continuous convex or concave tree outputs. -/
theorem component_bound (d : ℕ) (hd : 2 ≤ d) (T : CTree d)
    (hc : Continuous T.eval)
    (hs : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval) :
    2 ^ (d - Nat.card (interactionGraph T.eval).ConnectedComponent) ≤ T.leaves ∧
    2 ^ (d - blockCount T.eval) ≤ T.leaves := by
  sorry

/-- Theorem 2(1). Both classes attain the bound at every possible block count. -/
theorem component_attainment (d : ℕ) (hd : 2 ≤ d) (c : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) :
    (∃ T : CTree d, Continuous T.eval ∧ ConvexOn ℝ Set.univ T.eval ∧
      blockCount T.eval = c ∧ T.leaves = 2 ^ (d - c)) ∧
    (∃ T : CTree d, Continuous T.eval ∧ ConcaveOn ℝ Set.univ T.eval ∧
      blockCount T.eval = c ∧ T.leaves = 2 ^ (d - c)) := by
  sorry

/-- Theorem 2(2). Exact separate minima for nonseparable convex and
nonseparable concave continuous trees. -/
theorem convex_concave_minima (d : ℕ) (hd : 2 ≤ d) :
    leastLeaves d (ConvexOn ℝ Set.univ) = 2 ^ (d - 1) ∧
    leastLeaves d (ConcaveOn ℝ Set.univ) = 2 ^ (d - 1) := by
  sorry

/-- Theorem 2(2). The maximum and the sum of absolute adjacent differences
each attain the convex minimum. Their negatives attain the concave minimum. -/
theorem extremizers (d : ℕ) (hd : 2 ≤ d) (f : (Fin d → ℝ) → ℝ)
    (hf : f = (fun x => sSup (Set.range x)) ∨ f = pathVariation) :
    (∃ T : CTree d, T.eval = f ∧ Continuous T.eval ∧ ¬ Separable T.eval ∧
      ConvexOn ℝ Set.univ T.eval ∧ T.leaves = 2 ^ (d - 1)) ∧
    (∃ T : CTree d, T.eval = -f ∧ Continuous T.eval ∧ ¬ Separable T.eval ∧
      ConcaveOn ℝ Set.univ T.eval ∧ T.leaves = 2 ^ (d - 1)) := by
  sorry

/-- Theorem 2(3). A nonseparable real linear combination of continuous
convex or concave tree outputs forces both a product bound and a large term. -/
theorem decomposition_barrier (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (α : Fin k → ℝ) (T : Fin k → CTree d)
    (hc : ∀ r, Continuous (T r).eval)
    (hs : ∀ r, ConvexOn ℝ Set.univ (T r).eval ∨ ConcaveOn ℝ Set.univ (T r).eval)
    (hns : ¬ Separable (fun x => ∑ r, α r * (T r).eval x)) :
    2 ^ (d - 1) ≤ ∏ r, (T r).leaves ∧
    ∃ r, (2 : ℝ) ^ (((d : ℝ) - 1) / k) ≤ (T r).leaves := by
  sorry

/-- Theorem 3(1–2). For disjoint cones the leaf count dominates the sum
of the contributions from each cone and a quadratic in the private count. -/
theorem cone_bounds (d t N : ℕ) (ht : 2 ≤ t) (hd : t < d) (hN : 1 ≤ N)
    (A B Y : Fin N → Finset (Fin d)) (hg : DisjointGates t A B Y)
    (T : CTree d) (hc : Continuous T.eval) (hf : T.eval = gated t A B Y hg) :
    (∑ a, 2 ^ ((Y a).card - 1) * 2 ^ ((A a).card + (B a).card - 2)) ≤ T.leaves ∧
    (2 / 9 : ℝ) * ((d : ℝ) - t) ^ 2 ≤ T.leaves := by
  sorry

/-- Theorem 3(3). Logarithmic improvement for at least four disjoint cones
with exactly one private coordinate each. -/
theorem single_private_bound (d t N : ℕ) (ht : 2 ≤ t) (hd : t < d) (hN : 4 ≤ N)
    (A B Y : Fin N → Finset (Fin d)) (hg : DisjointGates t A B Y)
    (hq : ∀ a, (Y a).card = 1)
    (T : CTree d) (hc : Continuous T.eval) (hf : T.eval = gated t A B Y hg) :
    N = d - t ∧ (1 / 16 : ℝ) * (N : ℝ) ^ 2 *
      Real.sqrt (Real.logb 2 ((N : ℝ) / 2)) ≤ T.leaves := by
  sorry

/-- Theorem 4. In each dimension at least two a continuous nonseparable
tree achieves the polynomial upper bound with the stated strict comparison. -/
theorem polynomial_construction (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : CTree d, Continuous T.eval ∧ ¬ Separable T.eval ∧
      (T.leaves : ℝ) ≤ 48 * (d : ℝ) ^ (Real.logb 10 320) ∧
      48 * (d : ℝ) ^ (Real.logb 10 320) < 48 * (d : ℝ) ^ (2.5052 : ℝ) := by
  sorry

/-- Theorems 1 and 4. The unrestricted minimum lies between the explicit
super-polylogarithmic factor times dimension and the polynomial upper bound.
Together with the two exponential minima this gives the convexity gap. -/
theorem lambda_bounds (d : ℕ) (hd : 2 ≤ d) :
    (1 / 8 : ℝ) * d * (Real.logb 2 d) ^ ((1 : ℝ) / 4) *
      (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.sqrt (Real.logb 2 d)) ≤ leastLeaves d (fun _ => True) ∧
    (leastLeaves d (fun _ => True) : ℝ) ≤ 48 * (d : ℝ) ^ (Real.logb 10 320) := by
  sorry

/-- For arbitrary functions in dimension at least two the binary splitting
criterion agrees with the definition by the largest number of blocks. -/
theorem nonseparable_iff_one_block (d : ℕ) (hd : 2 ≤ d) (f : (Fin d → ℝ) → ℝ) :
    ¬ Separable f ↔ blockCount f = 1 := by
  sorry

end ComparisonTree
