import Reservations.PathAdvanceBranchBill
import Reservations.PathAdvanceOffSplit

/-!
# Chords to isolates force genuine cut vertices in the terminal graph

Even when the graph on terminals is disconnected, the two neighbors
in this statement lie in the same component before erasing W. This
allows counting higher-degree splits by decomposing that graph.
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

theorem terminal_neighbor_exit (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary)
    (wi : W ∈ q.isolates J) (vx : V ∈ usable R.graph J U) :
    ∃ P ∈ q.terminals J, R.graph.Adj W P ∧
      (remaining R.graph ((J.erase U).erase W)).Reachable V P := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  obtain ⟨vj,edge⟩ := mem_usable.mp vx
  have wt := mem_sdiff.mp (mem_filter.mp wi).1
  have we : W ∈ J.erase U := mem_erase.mpr
    ⟨fun e => wt.2 (e.symm ▸ uo),wt.1⟩
  have ve : V ∈ J.erase U := mem_erase.mpr ⟨edge.1.ne.symm,vj⟩
  have vi : V ∉ q.isolates J := fun h =>
    disjoint_left.mp (mem_filter.mp h).2 (usable_symm uj vx) uo
  have vw : V ≠ W := fun e => vi (e.symm ▸ wi)
  have path := (mem_filter.mp hj).2.core_biconnected.erase U uj V ve W we
  obtain ⟨Y,hy,wy,r⟩ := neighbor_of_reachable (core R.graph J) (J.erase U)
    (mem_erase.mpr ⟨vw,ve⟩) path

  have yj := (mem_erase.mp (mem_erase.mp hy).2).2
  exact ⟨Y,mem_sdiff.mpr ⟨yj,disjoint_left.mp (mem_filter.mp wi).2
    (mem_usable.mpr ⟨yj,wy⟩)⟩,wy.1,r.mono (Residual.remaining_le core_le _)⟩

def splitIsolates (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.isolates J).filter fun W =>
    ∃ P ∈ q.terminals J, R.graph.Adj W P ∧
      ∃ L ∈ q.terminals J, R.graph.Adj W L ∧
        ¬ (remaining R.graph ((q.terminals J).erase W)).Reachable P L

theorem isolate_contact_cut (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary)
    (wi : W ∈ q.isolates J) (uw : R.graph.Adj U W) : W ∈ q.splitIsolates J := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  obtain ⟨X,Y,_,pair⟩ := card_eq_two.mp
    (q.ordinary_degree (mem_filter.mp hj).1 uj uo)
  have wx : W ∉ usable R.graph J U :=
    fun h => disjoint_left.mp (mem_filter.mp wi).2 (usable_symm uj h) uo
  have split := chord_separates (mem_filter.mp hj).2 uj pair
    (mem_sdiff.mp (mem_filter.mp wi).1).1 uw wx
  obtain ⟨P,hp,wp,r⟩ := terminal_neighbor_exit (V:=X) hj hu wi (by rw [pair];simp)
  obtain ⟨L,hl,wl,t⟩ := terminal_neighbor_exit (V:=Y) hj hu wi (by rw [pair];simp)
  have sub : (q.terminals J).erase W ⊆ (J.erase U).erase W := erase_subset_erase _
    (fun V hv => mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hv).2 (eq.symm ▸ uo),
      (mem_sdiff.mp hv).1⟩)
  exact mem_filter.mpr ⟨wi,P,hp,wp,L,hl,wl,fun h => split (r.trans ((h.mono (remaining_mono _ sub)).trans t.symm))⟩



namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem claim_split : M.claimants.card ≤ (q.splitIsolates J).card := by
  have one (U) (hu : U ∈ M.claimants) : ∃ W ∈ q.pendantSet H T J U, W ∈ q.splitIsolates J := by
    obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
    obtain ⟨W,hw,uw⟩ := (M.assigned he).chord ok
    exact ⟨W,hw,isolate_contact_cut M.path.rel.1 (M.assigned he).owner (q.pendantSet_sub hw)
      (q.neighbors_mem uw).2⟩
  choose! pick hp hsp using one
  refine card_le_card_of_injOn pick hsp ?_
  intro U hu V hv eq
  by_contra ne
  exact disjoint_left.mp (q.pendantSet_disjoint ne) (hp U hu) (eq ▸ hp V hv)



end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.claim_split
