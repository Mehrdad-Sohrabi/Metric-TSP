import Reservations.PathAdvanceRouteSide
import Reservations.PathAdvanceCutStructure

/-!
# Counting senders to an isolate inside a tree component

Different ordinary senders force different terminal neighbors of W.
This gives a bound of two on each component even if W itself has
arbitrarily many ordinary neighbors.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem BranchArrow.same_component (a : q.BranchArrow H T J e U X)
    (eligible : q.branchEligible H T J U X)
    (wi : W ∈ q.isolates J) (hw : W ∈ q.neighbors U)
    (outside : W ∉ q.pendantSet H T J U)
    (vo : V ∈ J ∩ q.ordinary) (ne : V ≠ U) (vw : R.graph.Adj V W)
    (path : (remaining (q.indexed T) (J.erase W)).Reachable V U) :
    ¬(remaining R.graph ((J.erase U).erase W)).Reachable X V := by
  have full := candidate_full a.b.rel.1 a.b.base a.b.tree a.b.keeps a.owner a.edge
    a.labelEq a.adj (eligible.2.imp_right And.left)
  obtain ⟨Y,v,_⟩ := a.b.other full a.adj
  have ve := mem_erase.mpr ⟨ne,mem_erase.mpr ⟨vw.ne,(mem_inter.mp vo).1⟩⟩
  obtain ⟨Z,hz,uz,r⟩ := neighbor_of_reachable (q.indexed T) (J.erase W) ve path
  have r' := r.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))
  by_cases hz' : (q.indexed H).Adj U Z
  · rcases v.limited Z (mem_erase.mp (mem_erase.mp hz).2).2 hz' with rfl|rfl
    · exact (a.other_contact eligible v wi hw outside vo ne vw r'.symm).elim
    have wx : W ∉ usable R.graph J U := fun h =>
      disjoint_left.mp (mem_filter.mp wi).2 (usable_symm v.inside h) (mem_inter.mp a.owner).2
    have split := chord_separates (mem_filter.mp a.b.rel.1).2 v.inside v.full
      (mem_sdiff.mp (mem_filter.mp wi).1).1 (q.neighbors_mem hw).2 wx
    have h := r.mono (remaining_le a.b.block_tree _)
    rw [erase_right_comm] at h
    exact fun reach => split (reach.trans h)
  have h := q.pendantSet_sub (a.b.extra_branch a.owner eligible.1 uz hz' r'.symm)
  exact ((mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp vo).2).elim

theorem distinct_arrivals
    (uo : U ∈ J ∩ q.ordinary) (vo : V ∈ J ∩ q.ordinary) (ne : V ≠ U)
    (pt : P ∈ q.terminals J) (pw : P ≠ W) (vw : V ≠ W)
    (xp : (remaining R.graph ((J.erase U).erase W)).Reachable X P)
    (yp : (remaining R.graph ((J.erase V).erase W)).Reachable Y P)
    (vy : R.graph.Adj V Y)
    (left : ¬(remaining R.graph ((J.erase U).erase W)).Reachable X V)
    (right : ¬(remaining R.graph ((J.erase V).erase W)).Reachable Y U) : False := by
  let S := (J.erase U).erase W
  let D := (J.erase V).erase W
  have ps : P ∈ S := mem_erase.mpr ⟨pw,mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp pt).2 (eq.symm ▸ (mem_inter.mp uo).2),(mem_sdiff.mp pt).1⟩⟩
  have vs : V ∈ S := mem_erase.mpr ⟨vw,mem_erase.mpr ⟨ne,(mem_inter.mp vo).1⟩⟩
  have reach : Y ∈ S ∧ (remaining R.graph S).Reachable X Y ∧
      (remaining R.graph D).Reachable Y Y := by
    refine propagate_reachable yp.symm (fun Z => Z ∈ S ∧ (remaining R.graph S).Reachable X Z ∧
      (remaining R.graph D).Reachable Y Z) ⟨ps,xp,yp⟩ ?_
    intro A B h step
    have yb := h.2.2.trans step.reachable
    obtain ⟨bw,b⟩ := mem_erase.mp step.2.2
    have bs : B ∈ S := mem_erase.mpr ⟨bw,mem_erase.mpr
      ⟨fun eq => right (eq ▸ yb),(mem_erase.mp b).2⟩⟩
    exact ⟨bs,h.2.1.trans (Adj.reachable (show (remaining R.graph S).Adj A B from
      ⟨step.1,h.1,bs⟩)),yb⟩
  exact left (reach.2.1.trans (Adj.reachable
    (show (remaining R.graph S).Adj Y V from ⟨vy.symm,reach.1,vs⟩)))

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def senders (W : Piece n) :=
  M.claimants.filter fun U => W ∈ q.neighbors U ∧ W ∉ q.pendantSet H T J U

theorem sender_count (wi : W ∈ q.isolates J) (sub : I ⊆ M.senders W)
    (conn : ∀ U ∈ I, ∀ V ∈ I, (remaining (q.indexed T) (J.erase W)).Reachable U V) :
    I.card ≤ ((q.terminals J).filter (R.graph.Adj W)).card := by
  have one (U) (hu : U ∈ I) : ∃ X P,
      P ∈ (q.terminals J).filter (R.graph.Adj W) ∧ R.graph.Adj U X ∧
      (remaining R.graph ((J.erase U).erase W)).Reachable X P ∧
      ∀ V ∈ I, V ≠ U → ¬(remaining R.graph ((J.erase U).erase W)).Reachable X V := by
    obtain ⟨hc,hw,out⟩ := mem_filter.mp (sub hu)
    obtain ⟨_,e,he,ok⟩ := mem_filter.mp hc
    have a := M.assigned he
    obtain ⟨P,pt,wp,r⟩ := terminal_neighbor_exit a.b.rel.1 a.owner wi a.usable_link
    refine ⟨M.tip e,P,mem_filter.mpr ⟨pt,wp⟩,(mem_usable.mp a.usable_link).2.1,r,?_⟩
    intro V hv ne
    obtain ⟨vc,vw,_⟩ := mem_filter.mp (sub hv)
    exact a.same_component ok wi hw out (M.sub (mem_filter.mp vc).1) ne
      (q.neighbors_mem vw).2 (conn V hv U hu)
  choose! tip pole hit adj reach avoid using one
  refine card_le_card_of_injOn pole (fun U hu => hit U hu) ?_
  intro U hu V hv eq
  by_contra une
  have uo := M.sub (mem_filter.mp (mem_filter.mp (sub hu)).1).1
  have vo := M.sub (mem_filter.mp (mem_filter.mp (sub hv)).1).1
  obtain ⟨pt,wp⟩ := mem_filter.mp (hit U hu)
  have vw := (q.neighbors_mem (mem_filter.mp (sub hv)).2.1).2
  exact distinct_arrivals uo vo (Ne.symm une) pt wp.ne.symm vw.ne (reach U hu)
    (eq ▸ reach V hv) (adj V hv) (avoid U hu V hv (Ne.symm une)) (avoid V hv U hu une)

theorem low_senders (low : W ∈ q.lowCuts J) (sub : I ⊆ M.senders W)
    (conn : ∀ U ∈ I, ∀ V ∈ I, (remaining (q.indexed T) (J.erase W)).Reachable U V) :
    I.card ≤ 2 :=
  (M.sender_count (mem_filter.mp (mem_filter.mp low).1).1 sub conn).trans (mem_filter.mp low).2

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.low_senders
