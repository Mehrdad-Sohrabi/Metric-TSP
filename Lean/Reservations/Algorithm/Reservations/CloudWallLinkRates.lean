import Reservations.ProposalRates
import Reservations.CloudWallSharedLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Instantiation of the stronger rate bound at the same two measured
poles as in ProposalRates, simultaneously for all off-pole shores. -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {n : ℕ} {x : Vec (n+1)} {P I U V : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

theorem shared_rates (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    (hU : U.Nonempty) (hV : V.Nonempty)
    (side : Admissible.Side x (up P) (Fin.last n) (up I))
    (small : excess x P ≤ 0.4) (C : Shore (n+1)) :
    ∃ p q, Rates x (up P) (up I) C (up U) (up V)
      (expected hx μ (up P) (up I) C (up U) (up V)) p q ∧
      ∀ {W : Shore n} (pos : 0 < μ.probEvent (InducesTreeOn P)), W ⊆ P → Disjoint W U → Disjoint W V →
        (pairSum x (up U) (up I) - p.link) + (pairSum x (up V) (up I) - q.link) +
          exitLoss hx μ P W pos ≤ (excess x P + excess x I)/2 := by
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
  refine ⟨measured hx μ P I U both,measured hx μ P I V both,?_,?_⟩
  · refine ⟨measured_bound hx μ hμ hi hd hu hU (om hv'.symm hv hV) pos joint both,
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

  intro W hp₀ hw hwu hwv
  exact linkLoss_and_exit hx μ hμ hp hi hd hp₀ joint hv hu hv'.symm hw hwv hwu

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.shared_rates
