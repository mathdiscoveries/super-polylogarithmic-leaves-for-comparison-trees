/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Main
public import SuperPolylogarithmicLeafLowerBoundNonseparable.GateExample
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Examples for the comparison tree statements

The two-coordinate maximum supplies a nonseparable convex tree.
Four mutually exclusive choices of a largest hub supply the gate examples.
-/

@[expose] public noncomputable section

namespace ComparisonTree.Sanity

/-- The larger of the two inputs, choosing the first one on ties. -/
def maxTwo : CTree 2 :=
  .node 0 1 (by decide) (.leaf (fun i => if i = 1 then 1 else 0) 0)
    (.leaf (fun i => if i = 0 then 1 else 0) 0)

theorem tree_leaf : (CTree.leaf 0 0 : CTree 2).leaves = 1 := rfl

theorem tree_node_ne_leaf : maxTwo ≠ CTree.leaf 0 0 := by
  intro he
  cases he

theorem leaves_two : (CTree.leaves maxTwo) = 2 := rfl

theorem leaves_ne_one : (CTree.leaves maxTwo) ≠ 1 := by rw [leaves_two]; decide

theorem eval_maxTwo : (CTree.eval maxTwo) = fun x => max (x 0) (x 1) := by
  funext x
  simp [maxTwo, CTree.eval, max_def]
  split <;> split <;> first | rfl | linarith

theorem eval_nonzero : (CTree.eval maxTwo) (fun _ => 1) ≠ 0 := by simp [eval_maxTwo]

theorem continuous_maxTwo : Continuous (CTree.eval maxTwo) := by
  rw [eval_maxTwo]
  exact (continuous_apply 0).max (continuous_apply 1)

theorem convex_maxTwo : ConvexOn ℝ Set.univ (CTree.eval maxTwo) := by
  have h (i : Fin 2) : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ => x i) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  rw [eval_maxTwo]
  exact (h 0).sup (h 1)

theorem separable_zero : Separable (fun _ : Fin 2 → ℝ => (0 : ℝ)) :=
  ⟨{0}, by decide, by decide, fun _ => 0, fun _ => 0, by simp⟩

/-- The rectangle with corners at the four Boolean inputs detects the interaction. -/
theorem nonseparable_maxTwo : ¬ Separable maxTwo.eval := by
  rw [eval_maxTwo]
  rintro ⟨A, ⟨i, hi⟩, ⟨j, hj⟩, g, h, hx⟩
  have hj' := Finset.mem_compl.mp hj
  have alt : (0 ∈ A ∧ 1 ∉ A) ∨ (0 ∉ A ∧ 1 ∈ A) := by
    fin_cases i <;> fin_cases j <;> simp_all
  have key (u v : ℝ) : max u v = g (fun _ => u) + h (fun _ => v) := by
    let x : Fin 2 → ℝ := fun k => if k ∈ A then u else v
    have ha : (fun k : ↥A => x k.val) = fun _ => u := by
      funext k
      simp [x, k.property]
    have hb : (fun k : ↥(Aᶜ) => x k.val) = fun _ => v := by
      funext k
      simp [x, Finset.mem_compl.mp k.property]
    have e := hx x
    rw [ha, hb] at e
    rw [← e]
    rcases alt with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> simp [x, h0, h1, max_comm]
  have h00 := key 0 0
  have h01 := key 0 1
  have h10 := key 1 0
  have h11 := key 1 1
  norm_num at h00 h01 h10 h11
  linarith

theorem blocks_zero : blockCount (fun _ : Fin 2 → ℝ => (0 : ℝ)) = 2 := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨by decide, le_rfl, id, Function.surjective_id, fun _ _ => 0, by simp⟩,
    fun _ hm => hm.2.1⟩

theorem blocks_ne_one : blockCount (fun _ : Fin 2 → ℝ => (0 : ℝ)) ≠ 1 := by
  rw [blocks_zero]
  decide

theorem cube_singleton : cube maxTwo.eval {0} = 1 := by
  norm_num [cube, eval_maxTwo]

theorem cube_ne_zero : cube maxTwo.eval {0} ≠ 0 := by simp [cube_singleton]

theorem kink_one : kink maxTwo.eval 0 1 ∅ = 1 := by
  norm_num [kink, cube, eval_maxTwo]

theorem kink_ne_zero : kink maxTwo.eval 0 1 ∅ ≠ 0 := by simp [kink_one]

theorem graph_edge : (interactionGraph maxTwo.eval).Adj 0 1 :=
  ⟨by decide, Or.inl ⟨∅, by simp, by simp, kink_ne_zero⟩⟩

theorem graph_no_loop : ¬ (interactionGraph maxTwo.eval).Adj 0 0 := fun h => h.1 rfl

theorem minimum_le_two : leastLeaves 2 (fun _ => True) ≤ 2 :=
  Nat.sInf_le ⟨maxTwo, continuous_maxTwo, nonseparable_maxTwo, trivial, leaves_two⟩

theorem minimum_ne_zero : leastLeaves 2 (fun _ => True) ≠ 0 := by
  have pos (T : CTree 2) : 0 < T.leaves := by
    induction T with
    | leaf => exact Nat.zero_lt_one
    | node _ _ _ _ _ hl hr => exact Nat.add_pos_left hl _
  intro he
  rcases Nat.sInf_eq_zero.mp he with ⟨T, _, _, _, hT⟩ | he'
  · exact (pos T).ne' hT
  · have hne : {n : ℕ | ∃ T : CTree 2, Continuous T.eval ∧ ¬ Separable T.eval ∧
        True ∧ T.leaves = n}.Nonempty :=
      ⟨2, maxTwo, continuous_maxTwo, nonseparable_maxTwo, trivial, leaves_two⟩
    exact hne.ne_empty he'

theorem path_one : pathVariation (fun i : Fin 2 => (i.val : ℝ)) = 1 := by
  norm_num [pathVariation, Fin.sum_univ_two]

theorem path_ne_zero : pathVariation (fun i : Fin 2 => (i.val : ℝ)) ≠ 0 := by
  rw [path_one]
  exact one_ne_zero

/-- Gate number a requires hub a to be strictly largest. -/
def upper (a : Fin 4) : Finset (Fin 8) := {a.castLE (by decide : 4 ≤ 8)}

/-- The three competing hubs for each gate. -/
def lower (a : Fin 4) : Finset (Fin 8) := {0, 1, 2, 3} \ upper a

/-- The last four coordinates belong to distinct gates. -/
def groups (a : Fin 4) : Finset (Fin 8) := {a.natAdd 4}

set_option maxHeartbeats 800000 in
theorem four_gates : DisjointGates 4 upper lower groups := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro a b hab x ha hb
  have cross : ∀ i j : Fin 4, i ≠ j → j.castLE (by decide : 4 ≤ 8) ∈ lower i := by decide
  exact (ha _ (Finset.mem_singleton_self _) _ (cross a b hab)).asymm
    (hb _ (Finset.mem_singleton_self _) _ (cross b a hab.symm))

theorem no_empty_groups : ¬ DisjointGates 4 upper lower (fun _ => ∅) :=
  fun h => Finset.not_nonempty_empty (h.1 0).2.2.2.2

theorem gated_zero : gated 4 upper lower groups four_gates 0 = 0 := by
  simp [gated, Finset.inf'_const, Finset.sup'_const]

theorem gated_ne_one : gated 4 upper lower groups four_gates 0 ≠ 1 := by
  rw [gated_zero]
  exact zero_ne_one

/-! ## Simultaneous witnesses for the hypotheses of each statement -/

theorem lambda_superpolylog_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ T : CTree d, ∃ _ : Continuous T.eval,
      ∃ _ : ¬ Separable T.eval, True :=
  ⟨2, le_rfl, maxTwo, continuous_maxTwo, nonseparable_maxTwo, trivial⟩

theorem lambda_omega_nonvacuous : ∃ k : ℝ, ∃ _ : 0 < k, True :=
  ⟨1, one_pos, trivial⟩

theorem components_blocks_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ T : CTree d, ∃ _ : Continuous T.eval, True :=
  ⟨2, le_rfl, maxTwo, continuous_maxTwo, trivial⟩

theorem component_bound_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ T : CTree d, ∃ _ : Continuous T.eval,
      ∃ _ : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval, True :=
  ⟨2, le_rfl, maxTwo, continuous_maxTwo, Or.inl convex_maxTwo, trivial⟩

theorem component_attainment_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ c : ℕ, ∃ _ : 1 ≤ c, ∃ _ : c ≤ d, True :=
  ⟨2, le_rfl, 1, le_rfl, by decide, trivial⟩

theorem convex_concave_minima_nonvacuous : ∃ d : ℕ, ∃ _ : 2 ≤ d, True :=
  ⟨2, le_rfl, trivial⟩

theorem extremizers_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ f : (Fin d → ℝ) → ℝ,
      ∃ _ : f = (fun x => sSup (Set.range x)) ∨ f = pathVariation, True :=
  ⟨2, le_rfl, pathVariation, Or.inr rfl, trivial⟩

theorem decomposition_barrier_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ k : ℕ, ∃ _ : 1 ≤ k, ∃ α : Fin k → ℝ, ∃ T : Fin k → CTree d,
      ∃ _ : ∀ r, Continuous (T r).eval,
      ∃ _ : ∀ r, ConvexOn ℝ Set.univ (T r).eval ∨ ConcaveOn ℝ Set.univ (T r).eval,
      ∃ _ : ¬ Separable (fun x => ∑ r, α r * (T r).eval x), True := by
  refine ⟨2, le_rfl, 1, le_rfl, fun _ => 1, fun _ => maxTwo, fun _ => continuous_maxTwo,
    fun _ => Or.inl convex_maxTwo, ?_, trivial⟩
  simpa using nonseparable_maxTwo

theorem cone_bounds_nonvacuous :
    ∃ d t N : ℕ, ∃ _ : 2 ≤ t, ∃ _ : t < d, ∃ _ : 1 ≤ N,
      ∃ A B Y : Fin N → Finset (Fin d), ∃ hg : DisjointGates t A B Y,
      ∃ T : CTree d, ∃ _ : Continuous T.eval, ∃ _ : T.eval = gated t A B Y hg, True := by
  obtain ⟨T, he⟩ := realized_gated four_gates
  exact ⟨8, 4, 4, by decide, by decide, by decide, upper, lower, groups, four_gates, T,
    he.symm ▸ continuous_gated four_gates, he, trivial⟩

theorem single_private_bound_nonvacuous :
    ∃ d t N : ℕ, ∃ _ : 2 ≤ t, ∃ _ : t < d, ∃ _ : 4 ≤ N,
      ∃ A B Y : Fin N → Finset (Fin d), ∃ hg : DisjointGates t A B Y,
      ∃ _ : ∀ a, (Y a).card = 1, ∃ T : CTree d, ∃ _ : Continuous T.eval,
      ∃ _ : T.eval = gated t A B Y hg, True := by
  obtain ⟨T, he⟩ := realized_gated four_gates
  exact ⟨8, 4, 4, by decide, by decide, le_rfl, upper, lower, groups, four_gates,
    fun _ => Finset.card_singleton _, T, he.symm ▸ continuous_gated four_gates, he, trivial⟩

theorem polynomial_construction_nonvacuous : ∃ d : ℕ, ∃ _ : 2 ≤ d, True :=
  ⟨2, le_rfl, trivial⟩

theorem lambda_bounds_nonvacuous : ∃ d : ℕ, ∃ _ : 2 ≤ d, True :=
  ⟨2, le_rfl, trivial⟩

theorem nonseparable_iff_one_block_nonvacuous :
    ∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ _ : (Fin d → ℝ) → ℝ, True :=
  ⟨2, le_rfl, maxTwo.eval, trivial⟩

end ComparisonTree.Sanity
