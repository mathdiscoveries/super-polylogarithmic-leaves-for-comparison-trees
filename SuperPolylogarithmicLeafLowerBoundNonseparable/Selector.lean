/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Definitions
public import Mathlib.Tactic.FinCases

/-! # Selecting the top pair in a block of five -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

namespace Five

/-- The smaller winner, the other winner and the largest loser. -/
structure Result where
  u : Fin 5
  w : Fin 5
  v : Fin 5
  deriving DecidableEq

def Result.pair (o : Result) : Finset (Fin 5) := {o.u, o.w}

/-- Intermediate decision tree with triples as outputs. -/
inductive Plan
  | out (u w v : Fin 5)
  | ask (i j : Fin 5) (l r : Plan)

open Plan

def run (x : Fin 5 → ℝ) : Plan → Result
  | out u w v => ⟨u,w,v⟩
  | ask i j l r => if x i < x j then run x l else run x r

/-- Add the costs of the continuations over all syntactic leaves. -/
def price (f : Result → ℕ) : Plan → ℕ
  | out u w v => f ⟨u,w,v⟩
  | ask _ _ l r => price f l + price f r

def finish (a b c e z : Fin 5) : Plan :=
  ask b c
    (ask z b (out c e b) (ask z c (out c e z) (ask z e (out z e c) (out e z c))))
    (ask b z (ask z e (out z e b) (out e z b))
      (ask a z (ask z c (out b e c) (out b e z))
        (ask a c (out b e c) (out b e a))))

def duel (a b c e : Fin 5) := ask b e (finish a b c e 4) (finish c e a b 4)
def second (a b : Fin 5) := ask 2 3 (duel a b 2 3) (duel a b 3 2)
def plan := ask 0 1 (second 0 1) (second 1 0)

end Five
end ComparisonTree
