import Reservations.ProposalLinkShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The single internal crossing estimate at either proposed pole -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 4800
variable {n : ℕ} {x : Vec (n+1)} {P I U V Q : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

theorem inner_mass (hu : U ⊆ P) :
    ∑ e ∈ inner P U, edgeMean μ e =
      2 + excess x U - pairSum x (up U) (up P)ᶜ := by
  have hh : up (P \ U) = up P \ up U := image_sdiff _ _ (Fin.castSucc_injective n)
  have hs := upper_sub hu
  have hU : (up U)ᶜ = up P \ up U ∪ (up P)ᶜ := by
    ext v
    simp only [mem_compl,mem_union,mem_sdiff]
    have : v ∈ up U → v ∈ up P := @hs v
    tauto
  have hd : Disjoint (up P \ up U) (up P)ᶜ :=
    disjoint_left.mpr fun _ he hn => mem_compl.mp hn (mem_sdiff.mp he).1
  rw [inner_eq hu,between_mass μ disjoint_sdiff_self_right.symm,hh]
  change _ = 2 + (cutSum x (up U)-2) - _
  rw [cutSum_eq_pairSum,hU,pairSum_union_right x _ hd]
  ring

theorem crossing_average (pos : 0 < μ.probEvent (InducesTreeOn P)) (hu : U ⊆ P)
    (hn : U.Nonempty) (hf : (P \ U).Nonempty) :
    2 ≤ crossingProb μ P U + ∑ e ∈ inner P U, conditionalEdge μ P e := by
  let p := onRegion μ P pos
  let f (T : Sample n) := if oneInside P U T.val then (1:ℝ) else 0
  let g (T : Sample n) := ∑ e ∈ inner P U, present e T
  have hc : p.avg f = crossingProb μ P U := onRegion_event μ P pos (oneInside P U)
  have hg : p.avg g = ∑ e ∈ inner P U, conditionalEdge μ P e := by
    unfold g
    rw [Law.avg_sum p (inner P U) present]
    exact sum_congr rfl fun e _ => onRegion_event μ P pos (fun T => e ∈ T)
  rw [← hc,← hg,← Law.avg_add,← p.avg_const 2]
  unfold Law.avg
  refine sum_le_sum fun T _ => ?_
  by_cases h : InducesTreeOn P T.val
  · have h1 : 1 ≤ (inner P U ∩ T.val).card := by
      rw [crossing_count h hu hn hf]
      omega
    apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
    dsimp only [f,g]
    rw [← times_sum,times,inter_comm T.val]
    by_cases h2 : oneInside P U T.val
    · rw [ite_eq_left h2]
      unfold oneInside at h2
      norm_num [h2]
    rw [ite_eq_right h2]
    unfold oneInside at h2
    have h3 : 2 ≤ (inner P U ∩ T.val).card := by omega
    rw [zero_add]
    exact_mod_cast h3
  have zero : p.mass T = 0 := by simp [p,onRegion,h]
  rw [zero,zero_mul,zero_mul]

include hx in
theorem crossing_bound (hμ : IsMaxEntropyLimit μ) (pos : 0 < μ.probEvent (InducesTreeOn P))
    (hu : U ⊆ P) (hn : U.Nonempty) (hf : (P \ U).Nonempty) :
    pairSum x (up U) (up P)ᶜ - excess x U - excess x P/2 ≤ crossingProb μ P U := by
  obtain ⟨mono,_,sum,_⟩ := conditional_shift hx μ hμ P (hn.mono hu) pos
  have h : (∑ e ∈ inner P U, (conditionalEdge μ P e - edgeMean μ e)) ≤ excess x P/2 :=
    (sum_le_sum_of_subset_of_nonneg (show inner P U ⊆ internalEdges P from inter_subset_right)
      (fun e he _ => sub_nonneg.mpr (mono e he))).trans_eq sum
  rw [sum_sub_distrib,inner_mass μ hu] at h
  linarith only [h,crossing_average μ pos hu hn hf]

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.crossing_bound
