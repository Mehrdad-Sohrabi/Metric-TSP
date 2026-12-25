import Reservations.PathAdvanceIncoming

/-!
# Counting sources after reversing a fraction of each direction

An isolate can have at most two new sources. If a double owner has
two old sources, the isolate cannot have any new source.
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

def twoContacts (q : Schedule R R.children) (J : Finset (Piece n)) (W : Piece n) :=
  (J ∩ q.ordinary).filter fun U => W ∈ q.neighbors U ∧
    ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors U

theorem Straight.two_contacts (b : q.Straight H T J) (hw : W ∈ q.isolates J) :
    (q.twoContacts J W).card ≤ 2 := by
  have sub : q.twoContacts J W ⊆ J ∩ q.ordinary := filter_subset _ _
  refine b.exposed_le sub ?_
  intro U hu
  obtain ⟨ho,_,Z,hz,zw,uz⟩ := mem_filter.mp hu
  have wt := mem_sdiff.mp (mem_filter.mp hw).1
  have zt := mem_sdiff.mp (mem_filter.mp hz).1
  have wj := mem_erase.mpr ⟨zw.symm,mem_erase.mpr
    ⟨show W ≠ U from fun eq => wt.2 (eq.symm ▸ (mem_inter.mp ho).2),wt.1⟩⟩
  have reach (V) (hv : V ∈ (q.twoContacts J W).erase U) :
      (remaining R.graph ((J.erase U).erase Z)).Adj V W := by
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    obtain ⟨vj,vo⟩ := mem_inter.mp (sub hv)
    exact ⟨(q.neighbors_mem (mem_filter.mp hv).2.1).2,
      mem_erase.mpr ⟨fun e => zt.2 (e ▸ vo),mem_erase.mpr ⟨ne,vj⟩⟩,wj⟩
  exact ⟨Z,hz,uz,fun V hv Y hy => (reach V hv).reachable.trans (reach Y hy).reachable.symm⟩

namespace MissBatch
variable (M : q.MissBatch H T J)

theorem sender_has_both (hu : U ∈ M.doubles) (uw : W ∈ q.stake H T J U) :
    M.senders W ⊆ q.twoContacts J W := by
  intro V hv
  have owner := M.single_sub (mem_filter.mp hv).1
  obtain ⟨Z,hz,vz⟩ := M.stake_link owner
  have out := (mem_filter.mp (M.senders_foreign hu uw hv)).2
  exact mem_filter.mpr ⟨M.sub owner,(mem_filter.mp hv).2,Z,(mem_filter.mp hz).1,
    fun eq => out (eq ▸ hz),vz⟩

namespace Intervals
variable {M} (A : M.Intervals)

def atTip (V : Piece n) := M.tip (A.link V)

def newcomers (W : Piece n) := M.singles.filter fun V =>
  W ∉ q.neighbors V ∧ W ∈ q.neighbors (A.atTip V)

theorem new_count (hw : W ∈ q.isolates J) : (A.newcomers W).card ≤ 2 := by
  have sub : A.newcomers W ⊆ J ∩ q.ordinary :=
    (filter_subset _ _).trans (M.single_sub.trans M.sub)
  refine M.path.exposed_le sub ?_
  intro U hu
  obtain ⟨us,no,_⟩ := mem_filter.mp hu
  obtain ⟨Z,hz,uz⟩ := M.stake_link (M.single_sub us)
  have zi := (mem_filter.mp hz).1
  have zt := mem_sdiff.mp (mem_filter.mp zi).1
  have wt := mem_sdiff.mp (mem_filter.mp hw).1
  have wz : W ≠ Z := fun eq => no (eq.symm ▸ uz)
  have wj := mem_erase.mpr ⟨wz,mem_erase.mpr ⟨show W ≠ U from fun eq =>
    wt.2 (eq.symm ▸ (mem_inter.mp (sub hu)).2),wt.1⟩⟩
  let D := (J.erase U).erase Z
  have reach (V) (hv : V ∈ (A.newcomers W).erase U) :
      (remaining R.graph D).Reachable V W := by
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    obtain ⟨vs,_,sees⟩ := mem_filter.mp hv
    obtain ⟨vj,vo⟩ := mem_inter.mp (sub hv)
    have a := A.arrow vs
    have nz : A.atTip V ≠ Z := fun eq =>
      q.isolate_no_heavy M.path.g.rel.1 M.path.base (show A.atTip V ∈ q.isolates J from eq.symm ▸ zi) a.adj.symm
    have nv : A.atTip V ≠ U := fun eq => no (eq ▸ sees)
    have yj : A.atTip V ∈ D := mem_erase.mpr
      ⟨nz,mem_erase.mpr ⟨nv,(mem_usable.mp a.usable_link).1⟩⟩
    have left : (remaining R.graph D).Adj V (A.atTip V) := ⟨M.path.le a.adj,
      mem_erase.mpr ⟨fun e => zt.2 (e ▸ vo),mem_erase.mpr ⟨ne,vj⟩⟩,yj⟩
    have right : (remaining R.graph D).Adj (A.atTip V) W := ⟨(q.neighbors_mem sees).2,yj,wj⟩
    exact left.reachable.trans right.reachable
  exact ⟨Z,zi,uz,fun V hv Y hy => (reach V hv).trans (reach Y hy).symm⟩

theorem fewer_old (hu : U ∈ M.doubles) (uw : W ∈ q.stake H T J U)
    (h : (A.newcomers W).Nonempty) : (M.senders W).card ≤ 1 := by
  obtain ⟨V,hv⟩ := h
  obtain ⟨vs,_,sees⟩ := mem_filter.mp hv
  obtain ⟨inside,fresh,other⟩ := M.fresh_tip hu uw (A.member V vs) vs sees
  have tip : A.atTip V ∈ q.twoContacts J W := mem_filter.mpr ⟨inside,sees,other⟩
  have out : A.atTip V ∉ M.senders W := fun h => fresh (M.single_sub (mem_filter.mp h).1)
  have size := (card_le_card (insert_subset tip (M.sender_has_both hu uw))).trans
    (M.path.two_contacts (mem_filter.mp uw).1)
  rw [card_insert_of_notMem out] at size
  omega

theorem foreign_tip_free (hu : U ∈ M.doubles) (uw : W ∈ q.stake H T J U)
    (hv : V ∈ M.senders W) : W ∉ q.neighbors (A.atTip V) := by
  have a := M.assigned (A.member V (mem_filter.mp hv).1)
  obtain ⟨X,hx,vx⟩ := a.stake_chord
  have out := (mem_filter.mp (M.senders_foreign hu uw hv)).2
  exact fun h => a.opposite_no_large hx vx (mem_filter.mp uw).1 (mem_filter.mp hv).2 out
    (q.neighbors_mem h).2

end Intervals
end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.new_count
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.fewer_old
