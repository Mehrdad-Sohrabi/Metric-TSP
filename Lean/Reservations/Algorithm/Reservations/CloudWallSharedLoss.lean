import Reservations.ProposalExitShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Losses of the two link probabilities and losses of conditional means
on the other exterior edges draw on one budget. The second conditioning
can only lower the remaining edge probabilities. -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 5000
variable {n : ℕ} {x : Vec (n+1)} {P I U V : Shore n} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

theorem link_le_conditional (hμ : IsMaxEntropyLimit μ)
    (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    {e : Edge n} (he : ¬ ∀ v ∈ e, v ∈ P) (heI : e ∉ internalEdges I) :
    conditionalLink μ P I e ≤ conditionalEdge μ P e := by
  let A := fun T : Finset (Edge n) => e ∈ T
  let B := fun T : Finset (Edge n) => I.card-1 ≤ (T ∩ internalEdges I).card
  have hb (T : Finset (Edge n)) (ht : IsSpanningTree n T) : B T ↔ InducesTreeOn I T := by
    unfold B
    rw [inter_comm T,tree_event_card hi ht]
    have := card_internal_inter_add_one_le ht hi
    omega
  have hA : EventDependsOn A {e} := by
    intro S T h
    have hh : e ∈ S ∩ ({e} : Finset (Edge n)) ↔ e ∈ T ∩ ({e} : Finset (Edge n)) := by rw [h]
    simpa [A] using hh
  have hB : EventDependsOn B (internalEdges I) := by intro S T h; unfold B; rw [h]
  have ext : ExteriorLabels P (internalEdges I) := by
    intro f hf g
    induction f using Sym2.ind with
    | _ a b =>
      exact disjoint_left.mp hd (mem_internalEdges_pair.mp hf).2.1 (g a (Sym2.mem_mk_left _ _))
  have neg := Conditioned.negative μ P hμ hp pos (A:=A) (B:=B) (fun _ _ h h' => h h')
    (fun _ _ h h' => le_trans h' (card_le_card (inter_subset_inter h Subset.rfl)))
    hA hB (fun f hf => (mem_singleton.mp hf).symm ▸ he) ext
    (disjoint_singleton_left.mpr heI)
  rw [onRegion_event μ P pos (fun T => A T ∧ B T),onRegion_event μ P pos A,onRegion_event μ P pos B] at neg
  have pB : μ.probEvent (fun T => B T ∧ InducesTreeOn P T) = base μ P I :=
    prob_same μ fun T ht => (and_congr_left (fun _ => hb T ht)).trans and_comm
  have pAB : μ.probEvent (fun T => (A T ∧ B T) ∧ InducesTreeOn P T) =
      μ.probEvent (fun T => e ∈ T ∧ bothTrees P I T) := by
    refine prob_same μ fun T ht => ?_
    rw [hb T ht,bothTrees,and_assoc]
    exact and_congr_right fun _ => and_comm
  rw [pB,pAB,← mul_div_assoc] at neg
  exact (div_le_iff₀ joint).mpr ((div_le_div_iff_of_pos_right pos).mp neg)

include hx in
theorem linkLoss_shared (hμ : IsMaxEntropyLimit μ)
    (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    {D : Finset (Edge n)} (ext : ExteriorLabels P D) (off : Disjoint D (internalEdges I))
    (away : Disjoint (betweenEdges V I ∪ betweenEdges U I) D) :
    linkLoss μ P I V + linkLoss μ P I U +
      (∑ e ∈ D, (edgeMean μ e - conditionalEdge μ P e)) ≤ (excess x P + excess x I)/2 := by
  have sub : D ⊆ exteriorSet P I := by
    intro e he
    exact mem_compl.mpr (fun h => (mem_union.mp h).elim
      (fun g => ext e he (mem_internalEdges.mp g).2) (disjoint_left.mp off he))
  have gain : (∑ e ∈ D, (edgeMean μ e - conditionalEdge μ P e)) ≤
      ∑ e ∈ D, (edgeMean μ e - conditionalLink μ P I e) :=
    sum_le_sum fun e he => sub_le_sub le_rfl
      (link_le_conditional μ hμ hp hi hd pos joint (ext e he) (disjoint_left.mp off he))
  refine le_trans (add_le_add le_rfl gain) ?_
  rw [linkLoss_eq μ hp hi hd hv,linkLoss_eq μ hp hi hd hu,
      ← sum_union (poles_apart hd hu hv hv'),← sum_union away,← link_sum hx μ hp hi hd joint]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (between_exterior hd hv) (between_exterior hd hu)) sub)
    fun e he _ => sub_nonneg.mpr (link_decrease μ hμ hp hi joint e he)

theorem linkLoss_and_exit (hμ : IsMaxEntropyLimit μ)
    (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (joint : 0 < base μ P I)
    (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    {W : Shore n} (hw : W ⊆ P) (wu : Disjoint W U) (wv : Disjoint W V) :
    linkLoss μ P I V + linkLoss μ P I U + exitLoss hx μ P W pos ≤
      (excess x P + excess x I)/2 := by
  let D := lifted (outer (up P) (up W))
  have wi : Disjoint W I := hd.symm.mono_left hw
  have cap (a b : Fin n) (he : s(a,b) ∈ D) : a ∈ W ∨ b ∈ W := by
    have back (v : Fin n) (h : v.castSucc ∈ up W) : v ∈ W := by
      obtain ⟨w,hw,eq⟩ := mem_image.mp h
      exact Fin.castSucc_injective n eq ▸ hw
    have h : s(a.castSucc,b.castSucc) ∈ betweenEdges (up W) (up P)ᶜ := (mem_filter.mp he).2
    exact (mem_betweenEdges_pair.mp h).imp (fun hl => back a hl.1) (fun hr => back b hr.1)
  have off : Disjoint D (internalEdges I) := by
    refine disjoint_left.mpr fun e he h => ?_
    induction e using Sym2.ind with
    | _ a b =>
      have g := (mem_internalEdges_pair.mp h).2
      exact (cap a b he).elim (fun f => disjoint_left.mp wi f g.1)
        (fun f => disjoint_left.mp wi f g.2)
  have apart {T : Shore n} (ht : Disjoint W T) : Disjoint D (betweenEdges T I) := by
    refine disjoint_left.mpr fun e he h => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_betweenEdges_pair.mp h with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact (cap a b he).elim (fun f => disjoint_left.mp ht f ha)
          (fun f => disjoint_left.mp wi f hb)
      exact (cap a b he).elim (fun f => disjoint_left.mp wi f ha)
        (fun f => disjoint_left.mp ht f hb)
  rw [exitLoss_eq hx μ pos hw]
  exact linkLoss_shared hx μ hμ hp hi hd pos joint hu hv hv' (exit_external hw) off
    (disjoint_union_right.mpr ⟨apart wv,apart wu⟩).symm

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.linkLoss_shared
#print axioms Reservations.Exterior.Proposals.linkLoss_and_exit
