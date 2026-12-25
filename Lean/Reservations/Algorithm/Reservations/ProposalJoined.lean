import Reservations.ProposalRegions
import Reservations.BernRegion
import Reservations.CrossingLaw
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Two regions exposed inside a single tree
A hit by the opposite pole joins the two induced trees by the only possible edge.
After this observation all conditions except the exit count depend only on the union.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
variable {n : ℕ} {P I U V Q : Shore n}

def connectedCard (P : Shore n) (T : Finset (Edge n)) :=
  (internalEdges P ∩ T).card = P.card - 1

def oneInside (P U : Shore n) (T : Finset (Edge n)) :=
  (inner P U ∩ T).card = 1

def selected (P I V : Shore n) (T : Finset (Edge n)) :=
  connectedCard P T ∧ connectedCard I T ∧ (betweenEdges V I ∩ T).Nonempty

def prepared (P I U V : Shore n) (T : Finset (Edge n)) :=
  oneInside P U T ∧ selected P I V T

theorem joined_count {T : Finset (Edge n)} (ht : IsSpanningTree n T)
    (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (hP : connectedCard P T) (hI : connectedCard I T) :
    (betweenEdges P I ∩ T).card ≤ 1 ∧
    ((betweenEdges P I ∩ T).Nonempty → InducesTreeOn (P ∪ I) T) := by
  have hpi : (P ∪ I).Nonempty := hp.mono subset_union_left
  have h := card_internal_inter_add_one_le ht hpi
  have e := card_internal_union_inter hd.symm T
  have e' := card_union_of_disjoint hd.symm
  have hh := card_pos.mpr hp
  have hhi := card_pos.mpr hi
  unfold connectedCard at hP hI
  refine ⟨by omega,fun hj => ?_⟩
  rw [tree_event_card hpi ht]
  have := card_pos.mpr hj
  omega

theorem selected.union {T : Finset (Edge n)} (ht : IsSpanningTree n T)
    (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P) (hv : V ⊆ P)
    (h : selected P I V T) : InducesTreeOn (P ∪ I) T :=
  (joined_count ht hp hi hd h.1 h.2.1).2
    (h.2.2.mono (inter_subset_inter (between_mono hv) (Subset.refl _)))

theorem determined_in {D : Finset (Edge n)} (hd : D ⊆ internalEdges Q)
    {T S : Finset (Edge n)} (h : insidePart Q T = insidePart Q S) : D ∩ T = D ∩ S := by
  ext e
  by_cases he : e ∈ D
  · have h' : e ∈ insidePart Q T ↔ e ∈ insidePart Q S := by rw [h]
    rw [mem_insidePart,mem_insidePart] at h'
    simp only [mem_inter,he,true_and]
    have hh := (mem_internalEdges.mp (hd he)).2
    exact ⟨fun h => (h'.mp ⟨h,hh⟩).1,fun h => (h'.mpr ⟨h,hh⟩).1⟩
  simp only [mem_inter,he,false_and]

theorem determined_out {D : Finset (Edge n)} (hd : ExteriorLabels Q D)
    {T S : Finset (Edge n)} (h : outsidePart Q T = outsidePart Q S) : D ∩ T = D ∩ S := by
  ext e
  by_cases he : e ∈ D
  · have h' : e ∈ outsidePart Q T ↔ e ∈ outsidePart Q S := by rw [h]
    simpa only [mem_inter,he,true_and,mem_outsidePart,hd _ he,not_false_eq_true,and_true] using h'
  simp only [mem_inter,he,false_and]

theorem inner_determined (hu : P ⊆ Q) (U : Shore n) : InsideDetermined Q (oneInside P U) := by
  intro T S he
  have hi : inner P U ⊆ internalEdges Q := by
    intro e hh
    obtain ⟨off,h⟩ := mem_internalEdges.mp (mem_inter.mp hh).2
    exact mem_internalEdges.mpr ⟨off,fun a ha => hu (h a ha)⟩
  unfold oneInside
  rw [determined_in hi he]

theorem selected_determined (hd : Disjoint I P) (hv : V ⊆ P) :
    InsideDetermined (P ∪ I) (selected P I V) := by
  intro T S he
  have hi : betweenEdges V I ⊆ internalEdges (P ∪ I) := by
    intro e hh
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_betweenEdges_pair.mp hh with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact mem_internalEdges_pair.mpr
          ⟨fun h => disjoint_left.mp hd hb (h ▸ hv ha),mem_union_left _ (hv ha),mem_union_right _ hb⟩
      exact mem_internalEdges_pair.mpr
        ⟨fun h => disjoint_left.mp hd ha (h.symm ▸ hv hb),mem_union_right _ ha,mem_union_left _ (hv hb)⟩
  have hs (Z : Shore n) (hz : Z ⊆ P ∪ I) : internalEdges Z ⊆ internalEdges (P ∪ I) := by
    intro e hh
    obtain ⟨off,h⟩ := mem_internalEdges.mp hh
    exact mem_internalEdges.mpr ⟨off,fun a ha => hz (h a ha)⟩
  unfold selected connectedCard
  rw [determined_in (hs P subset_union_left) he,determined_in (hs I subset_union_right) he,
    determined_in hi he]

theorem witness_determined (hd : Disjoint I P) (V : Shore n) :
    OutsideDetermined P (fun T => connectedCard I T ∧ (betweenEdges V I ∩ T).Nonempty) := by
  intro T S he
  have hI : ExteriorLabels P (internalEdges I) := by
    intro e hh ht
    induction e using Sym2.ind with
    | _ a b =>
      exact disjoint_left.mp hd (mem_internalEdges_pair.mp hh).2.1 (ht a (Sym2.mem_mk_left _ _))
  have hv : ExteriorLabels P (betweenEdges V I) := by
    intro e hh ht
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_betweenEdges_pair.mp hh with ⟨_,hb⟩|⟨_,ha⟩
      · exact disjoint_left.mp hd hb (ht b (Sym2.mem_mk_right _ _))
      exact disjoint_left.mp hd ha (ht a (Sym2.mem_mk_left _ _))
  dsimp only [connectedCard]
  rw [determined_out hI he,determined_out hv he]

theorem prepared_determined (hd : Disjoint I P) (hv : V ⊆ P) (U : Shore n) :
    InsideDetermined (P ∪ I) (prepared P I U V) :=
  fun _ _ he => and_congr (inner_determined subset_union_left U _ _ he)
    (selected_determined hd hv _ _ he)

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.prepared_determined
