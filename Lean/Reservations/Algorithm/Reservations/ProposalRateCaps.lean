import Reservations.ProposalShore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Both sampling probabilities in the assigned-pole calculation are at most one -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5900

def Rate.capped (p : Rate) := p.inside ≤ 1 ∧ p.link ≤ 1

variable {n : ℕ} {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

theorem prob_le {A B : Finset (Edge n) → Prop}
    (h : ∀ T, IsSpanningTree n T → A T → B T) : μ.probEvent A ≤ μ.probEvent B := by
  rw [probEvent_filter,probEvent_filter,sum_filter,sum_filter]
  refine sum_le_sum fun T _ => ?_
  by_cases zero : μ.prob T = 0
  · simp [zero]
  by_cases ha : A T
  · simp [ha,h T (μ.support_spanningTree T zero) ha]
  simp [ha]
  split_ifs <;> first | exact μ.prob_nonneg T | exact le_rfl

theorem measured_cap (hp : P.Nonempty) (hi : I.Nonempty) (U : Shore n)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) :
    (measured hx μ P I U both).capped := by
  constructor
  · exact (div_le_one pos).mpr (prob_le μ fun _ _ h => h.2)
  exact (div_le_one joint).mpr
    (prob_le μ (A:=selected P I U) (B:=bothTrees P I) fun _ ht h =>
      ⟨(tree_event_card hp ht).mpr h.1,(tree_event_card hi ht).mpr h.2.1⟩)

theorem capped_with_witness (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    (hU : U.Nonempty) (hV : V.Nonempty)
    (side : Admissible.Side x (up P) (Fin.last n) (up I))
    (small : excess x P ≤ 0.4) (C : Shore (n+1)) :
    ∃ p q, Rates x (up P) (up I) C (up U) (up V)
      (expected hx μ (up P) (up I) C (up U) (up V)) p q ∧ p.capped ∧ q.capped := by
  obtain ⟨a0,j0,haj,ymax⟩ := witness_excess hx hp side
  have pos := tree_probability_pos hx μ P hp (by linarith only [small])
  have joint : 0 < base μ P I := lt_of_lt_of_le (by linarith only [haj,j0,small])
    (joint_probability hx μ P I hp hi)
  have both := tree_probability_pos hx μ (P ∪ I) (hp.mono subset_union_left)
    (by linarith only [haj,a0,small])
  have om {A B : Shore n} (hd : Disjoint A B) (hb : B ⊆ P) (hn : B.Nonempty) :
      (P \ A).Nonempty := by
    obtain ⟨v,hv⟩ := hn
    exact ⟨v,mem_sdiff.mpr ⟨hb hv,disjoint_left.mp hd.symm hv⟩⟩
  refine ⟨measured hx μ P I U both,measured hx μ P I V both,?_,measured_cap hx μ hp hi U pos joint both,
    measured_cap hx μ hp hi V pos joint both⟩
  refine ⟨measured_bound hx μ hμ hi hd hu hU (om hv'.symm hv hV) pos joint both,
    measured_bound hx μ hμ hi hd hv hV (om hv' hu hU) pos joint both,
    linkLoss_bound hx μ hμ hp hi hd joint hv hu hv'.symm,?_,?_⟩
  · have h := exitLoss_sum hx μ hμ (hp.mono subset_union_left) both
      (hv.trans subset_union_left) (hu.trans subset_union_left) hv'.symm
    rw [← on_union]
    unfold exitLoss at h
    unfold outside measured ex
    change _ + _ - (cutSum x (up (P ∪ I)) - 2)/2 ≤ _ + _
    change _ + _ ≤ (cutSum x (up (P ∪ I)) - 2)/2 at h
    linarith only [h]
  have cap : pairSum x (up P) (up (P ∪ I))ᶜ ≤ 1.4 := by linarith only [ymax,small]
  refine le_trans ?_ (head_product hx μ hμ hp hi hd hu hv hv' pos joint both C)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [haj,j0,small] :
    0 ≤ 1 - (excess x P + excess x I)/2)
  exact add_le_add (measured_term hx μ hμ hp both U V C
    ((exit_upper hx μ hμ hp both hu).trans cap)) (measured_term hx μ hμ hp both V U C
    ((exit_upper hx μ hμ hp both hv).trans cap))

theorem capped_original_rates (hμ : IsMaxEntropyLimit μ) {D J A B : Shore (n+1)}
    (hr : Fin.last n ∉ D) (side : Admissible.Side x D (Fin.last n) J)
    (small : ex x D ≤ 0.4) (hu : A ⊆ D) (hv : B ⊆ D) (hv' : Disjoint A B)
    (hU : A.Nonempty) (hV : B.Nonempty) (C : Shore (n+1)) :
    ∃ p q, Rates x D J C A B (expected hx μ D J C A B) p q ∧ p.capped ∧ q.capped := by
  obtain ⟨P,rfl⟩ := from_nonroot hr
  obtain ⟨I,rfl⟩ := from_nonroot side.root
  obtain ⟨U,rfl⟩ := from_nonroot (show Fin.last n ∉ A from fun h => hr (hu h))
  obtain ⟨V,rfl⟩ := from_nonroot (show Fin.last n ∉ B from fun h => hr (hv h))
  exact capped_with_witness hx μ hμ (image_nonempty.mp (hU.mono hu)) (image_nonempty.mp side.ne)
    (pull_apart side.off) (pull_sub hu) (pull_sub hv) (pull_apart hv'.symm)
    (image_nonempty.mp hU) (image_nonempty.mp hV) side small C


end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.capped_original_rates
