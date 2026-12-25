import Reservations.ProposalConditional
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Exit counts on the connected union
The unique joining edge is incident to the opposite pole, so the counted
pole's exits are the same whether measured outside the cell or outside
the whole union. Both independent root draws are included.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
variable {n : ℕ} {P I U V Q : Shore n}

theorem outside_agrees {G : Edges n} {r : Fin n} (ht : ForestAway G r)
    (hi : Disjoint I P) (hp : r ∉ P) (hr : r ∉ I)
    (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U) (hP : Spans G P) (hI : Spans G I)
    (link : ∃ e ∈ G, e ∈ betweenEdges V I) :
    count G (outer P U) = count G (outer (P ∪ I) U) := by
  have none {a b} (he : s(a,b) ∈ G) (ha : a ∈ U) (hb : b ∈ I) : False := by
    obtain ⟨e,he',hl⟩ := link
    have heq := unique_join ht hi hp hr hP hI he he'
      (mem_betweenEdges_pair.mpr (.inl ⟨hu ha,hb⟩)) (between_mono hv hl)
    rw [heq] at hl
    rcases mem_betweenEdges_pair.mp hl with h|h
    · exact disjoint_left.mp hv' h.1 ha
    exact disjoint_left.mp hi h.2 (hu ha)
  unfold count
  congr 1
  apply Multiset.filter_congr
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have left : a ∈ U → b ∉ I := fun ha hb => none he ha hb
    have right : b ∈ U → a ∉ I := fun hb ha => none (Sym2.eq_swap ▸ he) hb ha
    simp only [outer,mem_betweenEdges_pair,mem_compl,mem_union]
    tauto

def up (P : Shore n) := P.image Fin.castSucc

theorem upper_disjoint (hd : Disjoint I P) : Disjoint (up I) (up P) :=
  disjoint_left.mpr fun _ ha hb => by
    obtain ⟨a,ha2,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb2,he⟩ := mem_image.mp hb
    exact disjoint_left.mp hd ha2 (Fin.castSucc_injective n he ▸ hb2)

theorem upper_sub (hu : U ⊆ P) : up U ⊆ up P := image_subset_image hu

theorem away_last (P : Shore n) : Fin.last n ∉ up P := by
  intro h
  obtain ⟨v,_,he⟩ := mem_image.mp h
  exact Fin.castSucc_ne_last v he

theorem one_lift (P U : Shore n) (T : Sample n) (i j : RootLabel n) :
    count (sampled T i j) (inner (up P) (up U)) = (inner P U ∩ T.val).card := by
  have h (a : RootLabel n) : bit (inner (up P) (up U)) a = 0 :=
    ite_eq_right (fun he => root_outside P a (mem_inter.mp he).2)
  have back : lifted (inner (up P) (up U)) = inner P U := by
    rw [up,up,Controls.Region.inner_map]
    ext e
    simp only [lifted,mem_filter,mem_univ,true_and]
    change liftLabel n e ∈ (inner P U).map (liftLabel n) ↔ _
    exact mem_map' _
  rw [counts_eq,h,h,back,times,inter_comm]
  rfl

theorem exit_external (hu : U ⊆ Q) :
    ExteriorLabels Q (lifted (outer (up Q) (up U))) := by
  apply away_cut
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_betweenEdges_pair.mp he with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact mem_cutEdges_iff''.mpr ⟨a,upper_sub hu ha,b,hb,rfl⟩
    exact mem_cutEdges_iff''.mpr ⟨b,upper_sub hu hb,a,ha,Sym2.eq_swap⟩

def exitEvent (Q U : Shore n) (i j : RootLabel n) (T : Finset (Edge n)) :=
  let D := outer (up Q) (up U)
  (lifted D ∩ T).card + bit D i + bit D j = 1

theorem exit_event (Q U : Shore n) (i j : RootLabel n) (T : Sample n) :
    exitEvent Q U i j T.val ↔ total (outer (up Q) (up U)) ((T,i),j) = 1 := by
  simp only [exitEvent,total,counts_eq,times,inter_comm T.val]

theorem exit_determined (hu : U ⊆ Q) (i j : RootLabel n) :
    OutsideDetermined Q (exitEvent Q U i j) := by
  intro T S h
  dsimp only [exitEvent]
  rw [determined_out (exit_external hu) h]

theorem selected_link {T : Sample n} (h : selected P I V T.val) (i j : RootLabel n) :
    ∃ e ∈ sampled T i j, e ∈ betweenEdges (up V) (up I) := by
  obtain ⟨e,he⟩ := h.2.2
  refine ⟨_,sampled_edge T i j (mem_inter.mp he).2,?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_betweenEdges_pair.mp (mem_inter.mp he).1 with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact mem_betweenEdges_pair.mpr (.inl
        ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩)
    exact mem_betweenEdges_pair.mpr (.inr ⟨mem_image_of_mem _ hb,mem_image_of_mem _ ha⟩)

theorem occurrence {T : Sample n} {i j : RootLabel n}
    (hp : P.Nonempty) (hi : I.Nonempty) (hd : Disjoint I P)
    (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    (h : prepared P I U V T.val) (exit : exitEvent (P ∪ I) U i j T.val) :
    Occurs (sampled T i j) (up P) (up I) (up U) (up V) := by
  have ht := mem_treeFamily.mp T.property
  have hP := sampled_spans T i j P ((tree_event_card hp ht).mpr h.2.1)
  have hI := sampled_spans T i j I ((tree_event_card hi ht).mpr h.2.2.1)
  have hlink := selected_link h.2 i j
  refine ⟨hP,hI,hlink,(one_lift P U T i j).trans h.1,?_⟩
  rw [outside_agrees (fun _ he hf => sample_split he hf) (upper_disjoint hd)
    (away_last P) (away_last I) (upper_sub hu) (upper_sub hv) (upper_disjoint hv') hP hI hlink]
  have h' := (exit_event _ _ _ _ T).mp exit
  unfold up at *
  rw [image_union] at h'
  exact h'

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.occurrence
