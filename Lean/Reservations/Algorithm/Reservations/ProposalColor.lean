import Reservations.ProposalReady
/-!
# Three colors suffice for exterior proposals
Each positive proposal avoids two possible later colors, one at
its named ancestor and one at its unique sampled exit.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 5600
variable {ι : Type*}

theorem three_colors (D : Finset ι) (R : ι → ι → Prop) (s : ι → ℕ)
    (higher : ∀ i ∈ D, ∀ j ∈ D, R i j → s i < s j)
    (bound : ∀ i ∈ D, (D.filter (R i)).card ≤ 2) :
    ∃ col : ι → Fin 3, ∀ i ∈ D, ∀ j ∈ D, R i j → col i ≠ col j := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h|h
    · subst D
      exact ⟨fun _ => 0,by simp⟩
    obtain ⟨i,hi,hmin⟩ := D.exists_min_image s h
    have sub := erase_subset i D
    obtain ⟨c,hc⟩ := ih (D.erase i) (erase_ssubset hi)
      (fun u hu v hv => higher u (sub hu) v (sub hv))
      (fun j hj => (card_le_card (filter_subset_filter _ sub)).trans (bound j (sub hj)))
    have hlt : ((D.filter (R i)).image c).card < (univ : Finset (Fin 3)).card :=
      lt_of_le_of_lt (card_image_le.trans (bound i hi)) (by simp)
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun u => if u = i then t else c u,?_⟩
    intro u hu v hv huv
    have hv' : v ≠ i := fun h => by
      subst v
      exact (not_le_of_gt (higher u hu i hi huv)) (hmin u hu)
    dsimp only
    rw [ite_eq_right hv']
    split
    · rename_i he
      subst u
      exact fun he => ht (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩,he.symm⟩)
    rename_i hu'
    exact hc u (mem_erase.mpr ⟨hu',hu⟩) v (mem_erase.mpr ⟨hv',hv⟩) huv

theorem one_third (D : Finset ι) (w : ι → ℝ) (col : ι → Fin 3) :
    ∃ E ⊆ D, (∀ i ∈ E, 0 < w i) ∧ (∀ i ∈ E, ∀ j ∈ E, col i = col j) ∧
      ∑ i ∈ D, w i ≤ 3 * ∑ i ∈ E, w i := by
  let S (a : Fin 3) := D.filter fun i => col i = a
  let t (a : Fin 3) := ∑ i ∈ S a, w i
  have ht : ∑ a, t a = ∑ i ∈ D, w i := by
    simp only [t,S,sum_filter]
    rw [sum_comm]
    simp
  obtain ⟨a,_,ha⟩ := univ.exists_max_image t univ_nonempty
  let E := (S a).filter fun i => 0 < w i
  have hE : E ⊆ S a := filter_subset _ _
  refine ⟨E,hE.trans (filter_subset _ _),fun i hi => (mem_filter.mp hi).2,
    fun i hi j hj => (mem_filter.mp (hE hi)).2.trans (mem_filter.mp (hE hj)).2.symm,?_⟩
  have hs : t a ≤ ∑ i ∈ E, w i := by
    simp only [t,E,sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    exact not_lt.mp (by assumption)
  have h := sum_le_sum ha
  rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith only [hs,h]

variable {n : ℕ} {c x : Vec n} {r : Fin n} {D : Finset ι}
  {P I C U : ι → Shore n} {G : Edges n} {p : ι → Label n}

def Clash (P U C : ι → Shore n) (p : ι → Label n) (i j : ι) :=
  P i ⊂ P j ∧ (P j = C i ∨ p j ∈ outer (P i) (U i))

theorem marked_injective (h : Hierarchy D P U)
    (hi : ∀ i ∈ D, p i ∈ inner (P i) (U i)) : Set.InjOn p ↑D := by
  intro i hid j hjd he
  by_contra ne
  have hl := hierarchy_local h hi i hid j hjd ne
    (by rw [← he]; exact (mem_inter.mp (hi i hid)).2)
  exact hl.2 (by rw [← he]; exact (mem_inter.mp (hi i hid)).1)

theorem proposal_coloring (h : Hierarchy D P U) (ne : ∀ i ∈ D, (P i).Nonempty)
    (hi : ∀ i ∈ D, p i ∈ inner (P i) (U i))
    (hp : ∀ i ∈ D, p i ∈ G)
    (hout : ∀ i ∈ D, count G (outer (P i) (U i)) = 1) (C : ι → Shore n) :
    ∃ col : ι → Fin 3, ∀ i ∈ D, ∀ j ∈ D, Clash P U C p i j → col i ≠ col j := by
  refine three_colors D (Clash P U C p) (fun i => (P i).card)
    (fun _ _ _ _ hc => card_lt_card hc.1) ?_
  intro i hid
  let B := D.filter (fun j => P j = C i)
  let H := D.filter (fun j => p j ∈ outer (P i) (U i))
  have hB : B.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    have he := hj'.trans hk'.symm
    by_contra hne
    rcases h.apart j hj k hk hne with ha | ⟨ha,_⟩ | ⟨ha,_⟩
    · obtain ⟨v,hv⟩ := ne j hj
      exact disjoint_left.mp ha hv (he ▸ hv)
    · exact ha.2 (le_of_eq he)
    exact ha.2 (le_of_eq he.symm)
  have hH : H.card ≤ 1 := by
    have ho := hout i hid
    unfold count at ho
    obtain ⟨e,he⟩ := Multiset.card_eq_one.mp ho
    have hf : ∀ j ∈ H, p j = e := by
      intro j hj
      obtain ⟨hj,hf⟩ := mem_filter.mp hj
      have h' := Multiset.mem_filter.mpr ⟨hp j hj,hf⟩
      rw [he] at h'
      exact Multiset.mem_singleton.mp h'
    exact card_le_one.mpr fun j hj k hk => marked_injective h hi (mem_filter.mp hj).1
      (mem_filter.mp hk).1 ((hf j hj).trans (hf k hk).symm)
  have hs : D.filter (Clash P U C p i) ⊆ B ∪ H := by
    intro j hj
    obtain ⟨hj,_,hj'⟩ := mem_filter.mp hj
    exact mem_union.mpr (hj'.imp (fun hh => mem_filter.mpr ⟨hj,hh⟩)
      (fun hh => mem_filter.mpr ⟨hj,hh⟩))
  exact (card_le_card hs).trans ((card_union_le B H).trans (by omega))

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.proposal_coloring
