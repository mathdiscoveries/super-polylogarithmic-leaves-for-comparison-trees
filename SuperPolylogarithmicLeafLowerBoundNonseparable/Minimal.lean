/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Convex

/-! # Two ordered regions at a minimal change of slope -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

/-- Paths reached by some input respecting a specified strict order of levels. -/
def slice (T : CTree d) (r : Fin d → ℝ) : Finset (List Bool) := by
  classical
  exact (paths T).filter fun a => ∃ x, (∀ i j, r i < r j → x i < x j) ∧ trace T x = a

theorem slice_mem (T : CTree d) (r x : Fin d → ℝ)
    (h : ∀ i j, r i < r j → x i < x j) : trace T x ∈ slice T r := by
  classical
  exact mem_filter.mpr ⟨trace_mem T x,x,h,rfl⟩

/-- A merged partition on a slice makes the cube modular on admissible cuts. -/
theorem slice_certificate {T : CTree d} (hc : Continuous T.eval)
    {p : Fin d → Fin d} {r : Fin d → ℝ} (hp : Refines p r) :
    ∃ q : Fin d → Fin d, Refines p q ∧ Refines q r ∧
      2 ^ (countBlocks p - countBlocks q) ≤ (slice T r).card ∧
      ∃ w : Fin d → ℝ, ∀ A : Finset (Fin d),
        (∀ i j, r i < r j → i ∈ A → j ∈ A) →
        (∀ i j, q i = q j → i ∈ A → j ∈ A) → cube T.eval A = ∑ i ∈ A, w i := by
  obtain ⟨q,z,hq,hr,hn,_,he⟩ := certificate T hp 0 (slice T r) (fun x hx => slice_mem T r x hx.1)
  exact ⟨q,hq,hr,hn,certified_cube hc hr z he⟩

theorem count_collapsed {S : Finset (Fin d)} {q : Fin d → Fin d}
    (h : ∀ i ∈ S, ∀ j ∈ S, q i = q j) : countBlocks q ≤ d - S.card + 1 := by
  have e : univ.image q = S.image q ∪ Sᶜ.image q := by rw [← image_union,union_compl]
  have hu : (S.image q).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact h i hi j hj
  rw [countBlocks,e,add_comm]
  apply (card_union_le ..).trans
  exact Nat.add_le_add hu (by simpa [card_compl] using (card_image_le (s := Sᶜ) (f := q)))

/-- A nontrivial split would make the change of slope a sum of changes on
two proper subsets. -/
theorem minimal_collapse {f : (Fin d → ℝ) → ℝ} {S : Finset (Fin d)} {y : Fin d}
    {q : Fin d → Fin d} {w : Fin d → ℝ}
    (h : marginal f y S ≠ marginal f y ∅)
    (hmin : ∀ U, U ⊂ S → marginal f y U = marginal f y ∅)
    (he : ∀ U, U ⊆ S → (∀ i j, q i = q j → i ∈ U → j ∈ U) →
      marginal f y U = marginal f y ∅ + ∑ i ∈ U, w i)
    (hS : ∀ i j, q i = q j → i ∈ S → j ∈ S) :
    ∀ i ∈ S, ∀ j ∈ S, q i = q j := by
  intro i hi j hj
  by_contra hn
  let A := S.filter fun a => q a = q i
  let B := S.filter fun a => ¬q a = q i
  have hs : A ⊂ S := ⟨filter_subset ..,fun e => (Ne.symm hn) (mem_filter.mp (e hj)).2⟩
  have ht : B ⊂ S := ⟨filter_subset ..,fun e => (mem_filter.mp (e hi)).2 rfl⟩
  have a := he A hs.1 (by
    intro u v huv hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hS _ _ huv hu,huv.symm.trans he⟩)
  have b := he B ht.1 (by
    intro u v huv hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hS _ _ huv hu,fun e => he (huv.trans e)⟩)
  have c : (∑ i ∈ A,w i) + ∑ i ∈ B,w i = ∑ i ∈ S,w i :=
    sum_filter_add_sum_filter_not ..
  apply h
  rw [he S (Subset.refl _) hS,← c]
  linarith [hmin A hs,hmin B ht]

/-- Compare the regions immediately above and below a minimal upper set. -/
theorem minimal_product {T : CTree d} (hc : Continuous T.eval)
    {S : Finset (Fin d)} {y : Fin d} (hy : y ∉ S)
    (h : marginal T.eval y S ≠ marginal T.eval y ∅)
    (hmin : ∀ U, U ⊂ S → marginal T.eval y U = marginal T.eval y ∅)
    (r s : Fin d → ℝ) (hrs : Refines r s) (hsr : Refines s r)
    (hr : ∀ i ∈ S, ∀ j, r j ≤ r i) (hs : ∀ i ∈ S, ∀ j, j ≠ y → s j ≤ s i)
    (ht : ∀ i, i ≠ y → s i < s y)
    (hu : ∀ i j, r i = r j → i ∈ S → j ∈ S) :
    2 ^ (S.card - 1) ≤ (slice T r).card * (slice T s).card := by
  obtain ⟨p,_,hp,cp,v,hv⟩ := slice_certificate hc (p := id) (r := r) (by
    intro i j e; exact congrArg r e)
  obtain ⟨q,hq,eq,cq,w,hw⟩ := slice_certificate hc (p := p) (r := s)
    (fun i j e => hrs i j (hp i j e))
  have hs' (i j) (e : s i = s j) (hi : i = y) : j = y := by
    subst i
    exact Classical.byContradiction fun hj => (ht j hj).ne e.symm
  have hS : ∀ i j, q i = q j → i ∈ S → j ∈ S :=
    fun i j e => hu i j (hsr i j (eq i j e))
  have hc' : countBlocks q ≤ d - S.card + 1 := by
    apply count_collapsed
    refine minimal_collapse (w := fun i => w i - v i) h hmin ?_ hS
    intro U hU eU
    have val (V : Finset (Fin d)) (hV : V ⊆ S)
        (eV : ∀ i j, q i = q j → i ∈ V → j ∈ V) :
        marginal T.eval y V = w y + ∑ i ∈ V, (w i - v i) := by
      rw [marginal,hv V (fun i j e hi => False.elim (e.not_ge (hr i (hV hi) j)))
        (fun i j e => eV i j (hq i j e)),hw (insert y V) ?_ ?_,
        sum_insert (notMem_mono hV hy),sum_sub_distrib]
      · ring
      · intro i j e hi
        by_cases hj : j = y
        · simp [hj]
        rcases mem_insert.mp hi with rfl|hi
        · exact False.elim (e.not_ge (ht _ hj).le)
        · exact False.elim (e.not_ge (hs i (hV hi) j hj))
      · intro i j e hi
        exact mem_insert.mpr ((mem_insert.mp hi).imp (hs' i j (eq i j e)) (eV i j e))
    rw [val U hU eU,val ∅ (empty_subset _) (by simp)]
    simp
  have hu' := Nat.mul_le_mul cp cq
  rw [count_id,← pow_add] at hu'
  apply le_trans _ hu'
  apply Nat.pow_le_pow_right (by decide)
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  omega

end ComparisonTree
