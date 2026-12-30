/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Chambers

/-! # Comparison certificates on ordered coordinate blocks -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Every possible syntactic path, including unreachable leaves. -/
def paths : CTree d → Finset (List Bool)
  | .leaf _ _ => {[]}
  | .node _ _ _ l r => (paths l).image (List.cons true) ∪ (paths r).image (List.cons false)

theorem trace_mem (T : CTree d) (x) : trace T x ∈ paths T := by
  induction T with
  | leaf => simp [paths,trace]
  | node i j _ l r hl hr =>
    simp only [trace,paths,mem_union]
    split
    · exact .inl (mem_image_of_mem _ hl)
    · exact .inr (mem_image_of_mem _ hr)

theorem paths_le (T : CTree d) : (paths T).card ≤ T.leaves := by
  induction T with
  | leaf => simp [paths,CTree.leaves]
  | node i j _ l r hl hr =>
    rw [paths,CTree.leaves]
    exact card_union_le .. |>.trans (Nat.add_le_add (card_image_le.trans hl) (card_image_le.trans hr))

/-- Inputs strictly follow the levels, with an extra order within each block. -/
def region (r : Fin d → ℝ) (p : Fin d → Fin d) (z x : Fin d → ℝ) :=
  (∀ i j, r i < r j → x i < x j) ∧
  ∀ i j, p i = p j → (x i < x j ↔ z i < z j)

/-- Block containment is a preorder on labellings and a partial order on the induced partitions. -/
def Refines {α β : Type} (p : Fin d → α) (q : Fin d → β) :=
  ∀ i j, p i = p j → q i = q j

/-- Number of nonempty blocks. -/
def countBlocks (p : Fin d → Fin d) := (univ.image p).card

variable {r z : Fin d → ℝ} {p : Fin d → Fin d}

theorem region_exists (hp : Refines p r) (z : Fin d → ℝ) :
    ∃ x, region r p z x := by
  obtain ⟨t,h⟩ := (refine_order r z).exists
  refine ⟨fun i => r i + t * z i,fun i j e => (h i j).mpr (.inl e),?_⟩
  intro i j e
  simpa [hp i j e] using h i j

/-- Redirect the first block to the second at a comparison within a level. -/
theorem merge (hp : Refines p r) (z : Fin d → ℝ) (i j : Fin d)
    (hr : r i = r j) (hne : p i ≠ p j) :
    ∃ q : Fin d → Fin d, ∃ w : Fin d → ℝ, Refines p q ∧ Refines q r ∧
      countBlocks p ≤ countBlocks q + 1 ∧
      ∀ x, region r q w x → region r p z x ∧ x i < x j := by
  let q := fun a => if p a = p i then p j else p a
  let u : Fin d → ℝ := fun a => if p a = p i then 0 else 1
  obtain ⟨t,ht⟩ := (refine_order u z).exists
  have hpq : Refines p q := fun a b h => by simp [q,h]
  refine ⟨q,fun a => u a + t * z a,hpq,?_,?_,?_⟩
  · intro a b h
    unfold q at h
    split at h <;> split at h
    · next e f => exact hp _ _ (e.trans f.symm)
    · next e _ => exact (hp _ _ e).trans (hr.trans (hp _ _ h))
    · next _ e => exact (hp _ _ h).trans (hr.symm.trans (hp _ _ e.symm))
    · exact hp _ _ h
  · have h : univ.image p ⊆ insert (p i) (univ.image q) := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      by_cases e : p b = p i
      · simp [e]
      · exact mem_insert_of_mem (mem_image.mpr ⟨b,mem_univ _,ite_eq_right e⟩)
    exact (card_le_card h).trans (card_insert_le ..)
  · intro x hx
    refine ⟨⟨hx.1, fun a b h => (hx.2 a b (hpq a b h)).trans ?_⟩,
      (hx.2 i j (by simp [q])).mpr ((ht i j).mpr (.inl (by simp [u,hne.symm])))⟩
    simpa [u,h] using ht a b

/-- The cost of identifying blocks is paid by the leaves available inside
the region. Each merge selects a side with at most half the current candidate traces,
allowing equality. -/
theorem certificate (T : CTree d) (hp : Refines p r) (z : Fin d → ℝ)
    (C : Finset (List Bool)) (hC : ∀ x, region r p z x → trace T x ∈ C) :
    ∃ q : Fin d → Fin d, ∃ w : Fin d → ℝ, Refines p q ∧ Refines q r ∧
      2 ^ (countBlocks p - countBlocks q) ≤ C.card ∧
      (∀ x, region r q w x → region r p z x) ∧
      ∀ x y, region r q w x → region r q w y → trace T x = trace T y := by
  induction T generalizing p z C with
  | leaf =>
    obtain ⟨x,hx⟩ := region_exists hp z
    exact ⟨p,z,fun _ _ => id,hp,by simpa using card_pos.mpr ⟨_,hC x hx⟩,fun _ => id,fun _ _ _ _ => rfl⟩
  | node i j h l s hl hs =>
    let A := C.filter fun a => a.head? = some true
    let B := C.filter fun a => a.head? ≠ some true
    have hab : A.card + B.card = C.card := card_filter_add_card_filter_not ..
    have step (p' : Fin d → Fin d) (z' : Fin d → ℝ) (hp' : Refines p' r)
        (hpq : Refines p p') (D : Finset (List Bool)) (U : CTree d) (b : Bool)
        (ih : ∀ (C' : Finset (List Bool)), (∀ x, region r p' z' x → trace U x ∈ C') →
          ∃ q : Fin d → Fin d, ∃ w : Fin d → ℝ, Refines p' q ∧ Refines q r ∧
          2 ^ (countBlocks p' - countBlocks q) ≤ C'.card ∧
          (∀ x, region r q w x → region r p' z' x) ∧
          ∀ x y, region r q w x → region r q w y → trace U x = trace U y)
        (hd : ∀ a, b :: a ∈ C → b :: a ∈ D)
        (hc : ∀ x, region r p' z' x → region r p z x ∧
          trace (.node i j h l s) x = b :: trace U x)
        (cost : countBlocks p ≤ countBlocks p' ∧ D.card ≤ C.card ∨
          countBlocks p ≤ countBlocks p' + 1 ∧ 2 * D.card ≤ C.card) :
        ∃ q : Fin d → Fin d, ∃ w : Fin d → ℝ, Refines p q ∧ Refines q r ∧
          2 ^ (countBlocks p - countBlocks q) ≤ C.card ∧
          (∀ x, region r q w x → region r p z x) ∧
          ∀ x y, region r q w x → region r q w y →
            trace (.node i j h l s) x = trace (.node i j h l s) y := by
      obtain ⟨q,w,hq,hr,hcost,hinc,he⟩ := ih (D.image List.tail) (fun x hx =>
        mem_image.mpr ⟨_,hd _ ((hc x hx).2 ▸ hC x (hc x hx).1),rfl⟩)
      refine ⟨q,w,fun a b e => hq a b (hpq a b e),hr,?_,fun a ha => (hc a (hinc a ha)).1,?_⟩
      · have hu := hcost.trans card_image_le
        rcases cost with ⟨h1,h2⟩|⟨h1,h2⟩
        · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right h1 _)).trans
            (hu.trans h2)
        · refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show countBlocks p - countBlocks q ≤ countBlocks p' - countBlocks q + 1 by omega)) ?_
          rw [pow_succ]
          omega
      · intro a b' ha hb
        rw [(hc a (hinc a ha)).2,(hc b' (hinc b' hb)).2,he a b' ha hb]
    have left (p' : Fin d → Fin d) (z' : Fin d → ℝ) (hp' : Refines p' r)
        (hpq : Refines p p') (hc : ∀ x, region r p' z' x → region r p z x ∧ x i < x j) :=
      step p' z' hp' hpq A l true (hl hp' z')
        (fun _ ha => mem_filter.mpr ⟨ha,rfl⟩)
        (fun x hx => ⟨(hc x hx).1,by rw [trace,ite_eq_left (hc x hx).2]⟩)
    have right (p' : Fin d → Fin d) (z' : Fin d → ℝ) (hp' : Refines p' r)
        (hpq : Refines p p') (hc : ∀ x, region r p' z' x → region r p z x ∧ ¬x i < x j) :=
      step p' z' hp' hpq B s false (hs hp' z')
        (fun _ ha => mem_filter.mpr ⟨ha,by simp⟩)
        (fun x hx => ⟨(hc x hx).1,by rw [trace,ite_eq_right (hc x hx).2]⟩)
    have same : Refines p p := fun _ _ => id
    rcases lt_trichotomy (r i) (r j) with e|e|e
    · exact left p z hp same (fun _ hx => ⟨hx,hx.1 _ _ e⟩) (.inl ⟨le_rfl,by omega⟩)
    · by_cases hq : p i = p j
      · by_cases hw : z i < z j
        · exact left p z hp same (fun _ hx => ⟨hx,(hx.2 i j hq).mpr hw⟩) (.inl ⟨le_rfl,by omega⟩)
        · exact right p z hp same (fun _ hx => ⟨hx,mt (hx.2 i j hq).mp hw⟩) (.inl ⟨le_rfl,by omega⟩)
      · by_cases ha : A.card ≤ B.card
        · obtain ⟨q,w,h1,h2,h3,h4⟩ := merge hp z i j e hq
          exact left q w h2 h1 h4 (.inr ⟨h3,by omega⟩)
        · obtain ⟨q,w,h1,h2,h3,h4⟩ := merge hp z j i e.symm (Ne.symm hq)
          exact right q w h2 h1 (fun a h => ⟨(h4 a h).1,(h4 a h).2.not_gt⟩) (.inr ⟨h3,by omega⟩)
    · exact right p z hp same (fun _ hx => ⟨hx,(hx.1 _ _ e).not_gt⟩) (.inl ⟨le_rfl,by omega⟩)

/-- A single label computes every upper indicator constant on the final blocks. -/
theorem certified_cube {T : CTree d} (hc : Continuous T.eval)
    (hp : Refines p r) (z : Fin d → ℝ)
    (he : ∀ x y, region r p z x → region r p z y → trace T x = trace T y) :
    ∃ w : Fin d → ℝ, ∀ A : Finset (Fin d),
      (∀ i j, r i < r j → i ∈ A → j ∈ A) →
      (∀ i j, p i = p j → i ∈ A → j ∈ A) → cube T.eval A = ∑ i ∈ A, w i := by
  obtain ⟨x,hx⟩ := region_exists hp z
  refine ⟨(label T x).1,fun A ha hb => ?_⟩
  obtain ⟨t,ht⟩ := (refine_order (bit A) x).exists
  let y := fun i => bit A i + t * x i
  have hy : region r p z y := by
    constructor
    · intro i j h
      apply (ht i j).mpr
      have hu : bit A i ≤ bit A j := by
        by_cases hi : i ∈ A
        · simp [bit,hi,ha i j h hi]
        · simp [bit,hi]; split <;> simp
      exact hu.lt_or_eq.imp_right fun e => ⟨e,hx.1 _ _ h⟩
    · intro i j h
      have eq : bit A i = bit A j := by simp [bit,show i ∈ A ↔ j ∈ A from
        ⟨hb i j h,hb j i h.symm⟩]
      exact (ht i j).trans (by simp [eq,hx.2 i j h])
  rw [cube_upper hc y A ?_,label_eq (he y x hy hx)]
  intro i hi j hij
  by_contra hj
  exact hij.not_gt ((ht j i).mpr (.inl (by simp [bit,hi,hj])))

end ComparisonTree
