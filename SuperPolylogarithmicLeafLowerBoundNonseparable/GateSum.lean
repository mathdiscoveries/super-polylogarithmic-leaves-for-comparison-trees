/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SuperPolylogarithmicLeafLowerBoundNonseparable.GateRank

/-! # Adding disjoint path costs over all active private subsets -/

@[expose] public noncomputable section

namespace ComparisonTree
open Finset
variable {d : ℕ}

variable {N t : ℕ} {A B Y : Fin N → Finset (Fin d)}
open scoped Classical

theorem private_card (hd : t < d) (hg : DisjointGates t A B Y) :
    ∑ a, (Y a).card = d - t := by
  have he : univ.biUnion Y = (hubs d t)ᶜ := by
    ext i
    simp [hubs,hg.2.1 i]
  have h : (hubs d t).card = t := by
    let f : Fin t → Fin d := fun i => ⟨i.val, i.isLt.trans hd⟩
    have e : hubs d t = univ.image f := by
      ext i
      simp only [hubs,mem_filter,mem_univ,true_and,mem_image]
      exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨j,rfl⟩; exact j.isLt⟩
    rw [e,card_image_of_injective _ (show Function.Injective f from
      fun _ _ e => Fin.ext (congrArg (Fin.val (n := d)) e)),card_univ,Fintype.card_fin]
  rw [← card_biUnion (show (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint Y from
    fun a _ b _ => hg.2.2.1 a b),he,card_compl,h,Fintype.card_fin]

theorem gate_sum {T : CTree d} (hc : Continuous T.eval)
    (hg : DisjointGates t A B Y) (hf : T.eval = gated t A B Y hg) :
    (∑ a, 2 ^ ((Y a).card - 1) * 2 ^ ((A a).card + (B a).card - 2)) ≤ T.leaves := by
  choose y hy using fun a => (hg.1 a).2.2.2.2
  let V := fun a => ((Y a).erase (y a)).powerset
  let F := fun a I => slice T (gateLevel t (A a) (B a) (insert (y a) I) (y a))
  let G := fun a => (V a).biUnion (F a)
  have sub {a I} (h : I ∈ V a) : insert (y a) I ⊆ Y a :=
    insert_subset (hy a) ((mem_powerset.mp h).trans (erase_subset ..))
  have dis : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint G := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨I,hi,ui⟩ := mem_biUnion.mp hu
    obtain ⟨J,hj,uj⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (gate_disjoint hc hg hf a b (y a) (y b) (sub hi) (sub hj)
      (fun e => disjoint_left.mp (hg.2.2.1 a b ne) (hy a) (sub hj (e (mem_insert_self ..))))) ui uj
  have incl : univ.biUnion G ⊆ paths T := by
    intro u hu
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hu
    obtain ⟨I,_,h'⟩ := mem_biUnion.mp h
    exact (mem_filter.mp h').1
  have bound := (card_le_card incl).trans (paths_le T)
  rw [card_biUnion dis] at bound
  refine le_trans (sum_le_sum ?_) bound
  intro a _
  have dis' : (V a : Set _).PairwiseDisjoint (F a) := by
    intro I hi J hj ne
    by_cases e : insert (y a) I ⊆ insert (y a) J
    · apply Disjoint.symm
      apply gate_disjoint hc hg hf a a _ _ (sub hj) (sub hi)
      intro h
      have hn {K} (hk : K ∈ V a) : y a ∉ K := fun m =>
        (mem_erase.mp (mem_powerset.mp hk m)).1 rfl
      have eq := congrArg (fun K : Finset (Fin d) => K.erase (y a)) (Subset.antisymm e h)
      exact ne (by simpa [hn hi,hn hj] using eq)
    · exact gate_disjoint hc hg hf a a _ _ (sub hi) (sub hj) e
  have size : (V a).card = 2 ^ ((Y a).card - 1) := by
    unfold V; rw [card_powerset,card_erase_of_mem (hy a)]
  unfold G
  rw [card_biUnion dis',← size,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun I hi => gate_cost hc hg hf a (sub hi) (mem_insert_self ..)

end ComparisonTree
