import Reservations.ProposalCrossing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Exterior mean bounds for the two proposals
Both counts use the same conditioning on the connected union. Their
combined decrease is bounded by the deficiency of this union.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 4800
variable {n : ℕ} {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

def exitLoss (Q U : Shore n) (both : 0 < μ.probEvent (InducesTreeOn Q)) :=
  pairSum x (up U) (up Q)ᶜ - exitMass hx μ Q U both

theorem exitLP (hu : U ⊆ Q) :
    lpCost (indicator (outer (up Q) (up U))) x = pairSum x (up U) (up Q)ᶜ := by
  have dis : Disjoint (up Q)ᶜ (up U) :=
    disjoint_left.mpr fun _ hh h => mem_compl.mp hh (upper_sub hu h)
  have eq : (edgeFinset (n+1)).filter (fun e => e ∈ outer (up Q) (up U)) = outer (up Q) (up U) := by
    ext e
    exact ⟨fun he => (mem_filter.mp he).2,fun he => mem_filter.mpr ⟨between_subset dis he,he⟩⟩
  unfold lpCost
  simp only [indicator,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,eq,outer_weight x (upper_sub hu)]

theorem exitLoss_eq (both : 0 < μ.probEvent (InducesTreeOn Q)) (hu : U ⊆ Q) :
    exitLoss hx μ Q U both =
      ∑ e ∈ lifted (outer (up Q) (up U)), (edgeMean μ e - conditionalEdge μ Q e) := by
  rw [exitLoss,exitMass,change_of_mean,exitLP hu,sub_sub_cancel]

theorem exit_sub (hu : U ⊆ Q) : lifted (outer (up Q) (up U)) ⊆ (internalEdges Q)ᶜ :=
  fun e he => mem_compl.mpr fun h => exit_external hu e he (mem_internalEdges.mp h).2

theorem exitLoss_nn (hμ : IsMaxEntropyLimit μ) (hq : Q.Nonempty)
    (both : 0 < μ.probEvent (InducesTreeOn Q)) (hu : U ⊆ Q) :
    0 ≤ exitLoss hx μ Q U both := by
  rw [exitLoss_eq hx μ both hu]
  have mono := (conditional_shift hx μ hμ Q hq both).2.1
  exact sum_nonneg fun e he => sub_nonneg.mpr (mono e (mem_compl.mp (exit_sub hu he)))

theorem exitLoss_le (hμ : IsMaxEntropyLimit μ) (hq : Q.Nonempty)
    (both : 0 < μ.probEvent (InducesTreeOn Q)) (hu : U ⊆ Q) :
    exitLoss hx μ Q U both ≤ excess x Q/2 := by
  rw [exitLoss_eq hx μ both hu]
  obtain ⟨_,h,_,sum⟩ := conditional_shift hx μ hμ Q hq both
  exact (sum_le_sum_of_subset_of_nonneg (exit_sub hu)
    (fun e he _ => sub_nonneg.mpr (h e (mem_compl.mp he)))).trans_eq sum

theorem exitLoss_sum (hμ : IsMaxEntropyLimit μ) (hq : Q.Nonempty)
    (both : 0 < μ.probEvent (InducesTreeOn Q)) (hu : U ⊆ Q) (hv : V ⊆ Q)
    (hd : Disjoint V U) :
    exitLoss hx μ Q V both + exitLoss hx μ Q U both ≤ excess x Q/2 := by
  have hd' : Disjoint (up Q)ᶜ (up Q) := disjoint_left.mpr fun _ hh => mem_compl.mp hh
  have h := poles_apart hd' (upper_sub hu) (upper_sub hv) (upper_disjoint hd)
  have hl : Disjoint (lifted (outer (up Q) (up V))) (lifted (outer (up Q) (up U))) :=
    disjoint_left.mpr fun _ he hf => disjoint_left.mp h (mem_filter.mp he).2 (mem_filter.mp hf).2
  rw [exitLoss_eq hx μ both hv,exitLoss_eq hx μ both hu,← sum_union hl]
  obtain ⟨_,mono,_,sum⟩ := conditional_shift hx μ hμ Q hq both
  exact (sum_le_sum_of_subset_of_nonneg (union_subset (exit_sub hv) (exit_sub hu))
    (fun e he _ => sub_nonneg.mpr (mono e (mem_compl.mp he)))).trans_eq sum

theorem exit_nonnegative (Q U : Shore n) (both : 0 < μ.probEvent (InducesTreeOn Q)) :
    0 ≤ exitMass hx μ Q U both :=
  sum_nonneg fun _ _ => mul_nonneg ((draws Q hx μ both).nonneg _) (Nat.cast_nonneg _)

theorem exit_upper (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty)
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I))) (hu : U ⊆ P) :
    exitMass hx μ (P ∪ I) U both ≤ pairSum x (up P) (up (P ∪ I))ᶜ := by
  have hh := exitLoss_nn hx μ hμ (hp.mono subset_union_left) both (hu.trans subset_union_left)
  refine (sub_nonneg.mp hh).trans ?_
  rw [pairSum_comm,pairSum_comm x (up P)]
  exact Admissible.pair_mono hx _ (upper_sub hu)

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.exitLoss_sum
#print axioms Reservations.Exterior.Proposals.exit_upper
