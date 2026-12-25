import Reservations.ProposalLinkEdges
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The two opposite-pole link probabilities and their combined decrease -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 5000
variable {n : ℕ} {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

theorem between_subset (hd : Disjoint I V) : betweenEdges V I ⊆ edgeFinset n := by
  apply Subset.trans _ (cutEdges_subset_edgeFinset V)
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  exact mem_cutEdges_iff''.mpr ⟨u,hu,v,mem_compl.mpr (disjoint_left.mp hd hv),rfl⟩

theorem between_mass (hd : Disjoint I V) :
    ∑ e ∈ betweenEdges V I, edgeMean μ e = pairSum x (up V) (up I) := by
  rw [edge_total,μ.expectedCard_eq_sum (between_subset hd),sum_betweenEdges (internal x) hd.symm]
  unfold up pairSum
  rw [sum_image (Fin.castSucc_injective n).injOn]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_image (Fin.castSucc_injective n).injOn]
  exact rfl

theorem link_identity (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P) (hv : V ⊆ P) :
    ∑ e ∈ betweenEdges V I, conditionalLink μ P I e = linkProb μ P I V := by
  let D := betweenEdges V I
  have hs : μ.probEvent (selected P I V) =
      μ.probEvent (fun T => bothTrees P I T ∧ (D ∩ T).Nonempty) := by
    apply prob_same
    intro T ht
    simp only [D,selected,bothTrees,tree_event_card hp ht,tree_event_card hi ht,connectedCard,
      and_assoc]
  rw [linkProb,hs]
  unfold conditionalLink
  rw [← sum_div]
  refine congrArg (· / base μ P I) ?_
  simp_rw [probEvent_filter,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : bothTrees P I T
  · have cap : (D ∩ T).card ≤ 1 := (card_le_card
      (inter_subset_inter (between_mono hv) (Subset.refl T))).trans
        (joined_count ht.1.1 hp hi hd ((tree_event_card hp ht.1.1).mp ht.1)
          ((tree_event_card hi ht.1.1).mp ht.2)).1
    simp only [ht,and_true,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter]
    by_cases he : (D ∩ T).Nonempty
    · have h : (D ∩ T).card = 1 := le_antisymm cap (card_pos.mpr he)
      rw [ite_eq_left he,h,Nat.cast_one,one_mul]
    have h : (D ∩ T).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    rw [ite_eq_right he,h,Nat.cast_zero,zero_mul]
  simp [ht]

theorem poles_apart (hi : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P) (hd : Disjoint V U) :
    Disjoint (betweenEdges V I) (betweenEdges U I) := by
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨u,hu',v,hv',rfl⟩ := (mem_filter.mp he).2
  rcases mem_betweenEdges_pair.mp hf with ⟨h,_⟩|⟨h,_⟩
  · exact disjoint_left.mp hd hu' h
  exact disjoint_left.mp hi hv' (hu h)

theorem between_exterior (hd : Disjoint I P) (hv : V ⊆ P) :
    betweenEdges V I ⊆ exteriorSet P I := by
  intro e he
  obtain ⟨v,hv',i,hi,rfl⟩ := (mem_filter.mp he).2
  apply mem_compl.mpr
  intro hh
  rcases mem_union.mp hh with h|h
  · exact disjoint_left.mp hd hi (mem_internalEdges_pair.mp h).2.2
  exact disjoint_left.mp hd (mem_internalEdges_pair.mp h).2.1 (hv hv')

def linkLoss (P I V : Shore n) :=
  pairSum x (up V) (up I) - linkProb μ P I V

theorem linkLoss_eq (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P) (hv : V ⊆ P) :
    linkLoss μ P I V =
      ∑ e ∈ betweenEdges V I, (edgeMean μ e - conditionalLink μ P I e) := by
  rw [sum_sub_distrib,link_identity μ hp hi hd hv,
    between_mass μ (hd.mono_right hv)]
  exact rfl

theorem linkLoss_nn (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (positive : 0 < base μ P I) (hv : V ⊆ P) :
    0 ≤ linkLoss μ P I V := by
  rw [linkLoss_eq μ hp hi hd hv]
  exact sum_nonneg fun e he => sub_nonneg.mpr
    (link_decrease μ hμ hp hi positive e (between_exterior hd hv he))

include hx in
theorem linkLoss_bound (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (positive : 0 < base μ P I) (hu : U ⊆ P) (hv : V ⊆ P)
    (hv' : Disjoint V U) :
    linkLoss μ P I V + linkLoss μ P I U ≤ (excess x P + excess x I)/2 := by
  rw [linkLoss_eq μ hp hi hd hv,linkLoss_eq μ hp hi hd hu,← sum_union (poles_apart hd hu hv hv'),
    ← link_sum hx μ hp hi hd positive]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (between_exterior hd hv)
    (between_exterior hd hu)) fun e he _ => sub_nonneg.mpr (link_decrease μ hμ hp hi positive e he)

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.linkLoss_bound
