import Reservations.ProposalProduct
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Marginal decrease on conditioning on two disjoint induced trees
The joint conditioning event is increasing on the support. Negative
association applies to each exterior edge. The total decrease is the
deficiency of the two internal forests.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
variable {n : ℕ} {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

def bothTrees (P I : Shore n) (T : Finset (Edge n)) :=
  InducesTreeOn P T ∧ InducesTreeOn I T

def conditionalLink (P I : Shore n) (e : Edge n) :=
  μ.probEvent (fun T => e ∈ T ∧ bothTrees P I T) / base μ P I

def exteriorSet (P I : Shore n) := (internalEdges P ∪ internalEdges I)ᶜ

theorem link_decrease (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (positive : 0 < base μ P I) (e : Edge n) (he : e ∈ exteriorSet P I) :
    conditionalLink μ P I e ≤ edgeMean μ e := by
  let J := internalEdges P ∪ internalEdges I
  let B := fun T : Finset (Edge n) =>
    P.card-1 ≤ (T ∩ internalEdges P).card ∧ I.card-1 ≤ (T ∩ internalEdges I).card
  have hb (T : Finset (Edge n)) (ht : IsSpanningTree n T) : B T ↔ bothTrees P I T := by
    unfold B bothTrees
    rw [inter_comm T,inter_comm T,tree_event_card hp ht,tree_event_card hi ht]
    have := card_internal_inter_add_one_le ht hp
    have := card_internal_inter_add_one_le ht hi
    omega
  have hmono : Monotone B := fun _ _ h h' =>
    ⟨le_trans h'.1 (card_le_card (inter_subset_inter h Subset.rfl)),
    le_trans h'.2 (card_le_card (inter_subset_inter h Subset.rfl))⟩
  have hdep : EventDependsOn B J := by
    intro S T h
    have part (D : Finset (Edge n)) (hd : D ⊆ J) : S ∩ D = T ∩ D := by
      have hh := congrArg (fun K => K ∩ D) h
      simpa only [inter_assoc,inter_eq_right.mpr hd] using hh
    dsimp only [B]
    rw [part _ subset_union_left,part _ subset_union_right]
  have hd : EventDependsOn (fun T => e ∈ T) {e} := by
    intro S T h
    have hh : e ∈ S ∩ ({e} : Finset (Edge n)) ↔ e ∈ T ∩ ({e} : Finset (Edge n)) := by rw [h]
    simpa using hh
  have neg := hμ.negAssoc_increasing (fun _ _ h h' => h h') hmono hd hdep
    (disjoint_singleton_left.mpr (mem_compl.mp he))
  rw [prob_same μ (fun T ht => and_congr_right fun _ => hb T ht),prob_same μ hb] at neg
  exact (div_le_iff₀ positive).mpr neg

theorem link_total (positive : 0 < base μ P I) (D : Finset (Edge n)) (k : ℕ)
    (hk : ∀ T, bothTrees P I T → (D ∩ T).card = k) :
    ∑ e ∈ D, conditionalLink μ P I e = k := by
  unfold conditionalLink
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_eq_iff positive.ne']
  change _ = _ * μ.probEvent (bothTrees P I)
  simp_rw [probEvent_filter,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : bothTrees P I T
  · simp only [hT,and_true,ite_true]
    rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,hk T hT]
  simp [hT]

theorem internal_disjoint (hd : Disjoint I P) :
    Disjoint (internalEdges P) (internalEdges I) := by
  refine disjoint_left.mpr fun e hP hI => ?_
  induction e using Sym2.ind with
  | _ a b => exact disjoint_left.mp hd (mem_internalEdges_pair.mp hI).2.1 (mem_internalEdges_pair.mp hP).2.1

include hx in
theorem link_sum (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (positive : 0 < base μ P I) :
    (∑ e ∈ exteriorSet P I, (edgeMean μ e - conditionalLink μ P I e)) =
      (excess x P + excess x I)/2 := by
  have h1 := link_total μ positive (internalEdges P) (P.card-1)
    (fun T h => (tree_event_card hp h.1.1).mp h.1)
  have h2 := link_total μ positive (internalEdges I) (I.card-1)
    (fun T h => (tree_event_card hi h.2.1).mp h.2)
  have h3 := link_total μ positive univ (n-1) (fun T h => by rw [univ_inter,h.1.1.2.1])
  have h4 := (edge_total μ (internalEdges P)).trans (internal_mean hx μ P hp)
  have h5 := (edge_total μ (internalEdges I)).trans (internal_mean hx μ I hi)
  have h6 := (sum_add_sum_compl (internalEdges P ∪ internalEdges I) (edgeMean μ)).trans
    (all_mean μ)
  have h7 := (sum_add_sum_compl (internalEdges P ∪ internalEdges I) (conditionalLink μ P I)).trans h3
  rw [sum_union (internal_disjoint hd)] at h6 h7
  rw [exteriorSet,sum_sub_distrib]
  linarith only [h1,h2,h4,h5,h6,h7]

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.link_sum
#print axioms Reservations.Exterior.Proposals.link_decrease
