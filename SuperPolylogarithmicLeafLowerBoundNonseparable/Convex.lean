/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.Components
public import SuperPolylogarithmicLeafLowerBoundNonseparable.Certificate

/-! # The exponential bound for convex and concave trees -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

variable {T : CTree d} {q : Fin d → Fin d}

theorem cube_empty (f : (Fin d → ℝ) → ℝ) : cube f ∅ = 0 := by simp [cube]; exact sub_self _

/-- Midpoint identity at two Boolean inputs. -/
theorem midpoint_cube (hc : Continuous T.eval) (A B : Finset (Fin d)) :
    2 * T.eval (((1/2 : ℝ) • bit A) + (1/2 : ℝ) • bit B) =
      T.eval (bit (A ∪ B)) + T.eval (bit (A ∩ B)) := by
  let x := ((1/2 : ℝ) • bit A) + (1/2 : ℝ) • bit B
  have hx (i) : 2 * x i = bit (A ∪ B) i + bit (A ∩ B) i := by
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> norm_num [x,bit,a,b]
  have hu : ∀ i j, x i ≤ x j → bit (A ∪ B) i ≤ bit (A ∪ B) j := by
    intro i j h
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
      by_cases c : j ∈ A <;> by_cases e : j ∈ B <;> norm_num [x,bit,a,b,c,e] at *
  have hi : ∀ i j, x i ≤ x j → bit (A ∩ B) i ≤ bit (A ∩ B) j := by
    intro i j h
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
      by_cases c : j ∈ A <;> by_cases e : j ∈ B <;> norm_num [x,bit,a,b,c,e] at *
  change 2 * T.eval x = _
  rw [eval_label T x,eval_weak hc x _ hu,eval_weak hc x _ hi]
  have e : 2 * (∑ i, (label T x).1 i * x i) =
      (∑ i, (label T x).1 i * bit (A ∪ B) i) + ∑ i, (label T x).1 i * bit (A ∩ B) i := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add,← hx]
    ring
  linarith

/-- The signed cube is submodular. -/
theorem signed_submodular (hc : Continuous T.eval)
    (hs : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ A B, s * cube T.eval (A ∪ B) + s * cube T.eval (A ∩ B) ≤
      s * cube T.eval A + s * cube T.eval B := by
  rcases hs with h|h
  · refine ⟨1,one_ne_zero,fun A B => ?_⟩
    have ht := h.2 (Set.mem_univ (bit A)) (Set.mem_univ (bit B))
      (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at ht
    unfold cube
    have he := midpoint_cube hc A B
    unfold bit at ht he
    linarith
  · refine ⟨-1,by norm_num,fun A B => ?_⟩
    have ht := h.2 (Set.mem_univ (bit A)) (Set.mem_univ (bit B))
      (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at ht
    have he := midpoint_cube hc A B
    unfold cube
    unfold bit at ht he
    linarith

theorem cube_split (hc : Continuous T.eval)
    (hs : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval)
    (A : Finset (Fin d)) (he : cube T.eval A + cube T.eval Aᶜ = cube T.eval univ)
    (X : Finset (Fin d)) :
    cube T.eval X = cube T.eval (X ∩ A) + cube T.eval (X ∩ Aᶜ) := by
  obtain ⟨s,hn,h⟩ := signed_submodular hc hs
  have a := h X A
  have b := h (X ∪ A) Aᶜ
  have c := h (X ∩ A) (X ∩ Aᶜ)
  rw [show X ∪ A ∪ Aᶜ = univ by ext; simp,
    show (X ∪ A) ∩ Aᶜ = X ∩ Aᶜ by ext; simp; tauto,← he,mul_add] at b
  rw [show X ∩ A ∪ X ∩ Aᶜ = X by ext; simp; tauto,
    show (X ∩ A) ∩ (X ∩ Aᶜ) = ∅ by ext; simp; tauto,cube_empty,mul_zero] at c
  apply mul_left_cancel₀ hn
  rw [mul_add]
  linarith

/-- Every comparison block cut that is tight on the cube separates interactions. -/
theorem no_cross (hc : Continuous T.eval)
    (hs : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval)
    (A : Finset (Fin d)) (he : cube T.eval A + cube T.eval Aᶜ = cube T.eval univ)
    {i j} (hi : i ∈ A) (hj : j ∉ A) : ¬ (interactionGraph T.eval).Adj i j := by
  intro h
  obtain ⟨_,S,_,_,hk⟩ := adj_iff.mp h
  apply hk
  have ha (U : Finset (Fin d)) : insert j U ∩ A = U ∩ A := by
    ext k
    by_cases e : k = j <;> simp [e,hj]
  have hb (U : Finset (Fin d)) : insert i U ∩ Aᶜ = U ∩ Aᶜ := by
    ext k
    by_cases e : k = i <;> simp [e,hi]
  rw [kink,cube_split hc hs A he (insert i S),cube_split hc hs A he (insert j S),
    cube_split hc hs A he S,cube_split hc hs A he (insert i (insert j S)),
    hb,hb,ha,insert_comm i j,ha]
  ring

theorem convex_merge (hc : Continuous T.eval)
    (hs : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval)
    (p : Fin d → Fin d) :
    ∃ q : Fin d → Fin d, Refines p q ∧
      2 ^ (countBlocks p - countBlocks q) ≤ T.leaves ∧
      ∀ i j, (interactionGraph T.eval).Adj i j → q i = q j := by
  have hp : Refines p (0 : Fin d → ℝ) := fun _ _ _ => rfl
  obtain ⟨q,z,hq,hr,hn,_,he⟩ := certificate T hp 0 (paths T) (fun x _ => trace_mem T x)
  obtain ⟨w,hw⟩ := certified_cube hc hr z he
  refine ⟨q,hq,hn.trans (paths_le T),fun i j hij => ?_⟩
  by_contra hne
  let A := univ.filter fun a => q a = q i
  refine no_cross hc hs A ?_ (by simp [A]) (by simp [A,Ne.symm hne]) hij
  rw [hw A (by simp) (by simp [A]; grind),hw Aᶜ (by simp) (by simp [A]; grind),
    hw univ (by simp) (by simp)]
  exact sum_add_sum_compl A w

theorem count_id (d : ℕ) : countBlocks (id : Fin d → Fin d) = d := by
  simp [countBlocks]

theorem count_surj (q : Fin d → Fin d) :
    ∃ b : Fin d → Fin (countBlocks q), Function.Surjective b ∧ Refines q b := by
  let e := equivFin (univ.image q)
  refine ⟨fun i => e ⟨q i,mem_image_of_mem _ (mem_univ _)⟩,?_,?_⟩
  · intro r
    obtain ⟨⟨a,ha⟩,hr⟩ := e.surjective r
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨i,hr⟩
  · exact fun i j h => congrArg e (Subtype.ext h)

/-- Theorem 2(1). Component and block versions of the exponential lower
bound for continuous convex or concave tree outputs. -/
theorem component_bound (d : ℕ) (hd : 2 ≤ d) (T : CTree d)
    (hc : Continuous T.eval)
    (hs : ConvexOn ℝ Set.univ T.eval ∨ ConcaveOn ℝ Set.univ T.eval) :
    2 ^ (d - Nat.card (interactionGraph T.eval).ConnectedComponent) ≤ T.leaves ∧
    2 ^ (d - blockCount T.eval) ≤ T.leaves := by
  obtain ⟨q,_,hn,he⟩ := convex_merge hc hs id
  obtain ⟨b,hb,hu⟩ := count_surj q
  have h := card_of_edges (interactionGraph T.eval) b hb (fun i j e => hu i j (he i j e))
  rw [count_id] at hn
  rw [(components_blocks d hd T hc).1,and_self]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left h d)).trans hn

end ComparisonTree
