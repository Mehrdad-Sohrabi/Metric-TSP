import Reservations.PathAdvanceTurnPrice
import Reservations.PathAdvanceTerminalCuts

/-!
# Endpoint cuts at reversed pole tips

A missed pole tip can have no further non-isolate neighbors when
another ordinary vertex is present. The singleton deficit pays for
the part missed by the isolate bonds at this pole. The assumption
of another ordinary vertex follows from the existence of a double.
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

theorem AssignedMiss.pole_link (a : q.AssignedMiss H T J e V L)
    (hl : L ∉ q.ordinary) (hu : U ∈ J ∩ q.ordinary) (vu : V ≠ U)
    (hy : Y ∈ J) (ny : Y ∉ q.isolates J) (edge : R.graph.Adj L Y) : Y = V := by
  by_contra ne
  have b := a.toArrowMiss.b
  have own := a.toArrowMiss.owner
  have step := a.toArrowMiss.adj
  have yj : Y ∈ J.erase V := mem_erase.mpr ⟨ne,hy⟩
  have reach := b.heavy_connected own hy ny
  obtain ⟨K,hk,vk,r⟩ := neighbor_of_reachable (q.indexed H) J yj reach.symm
  have nk : K ≠ L := by
    intro eq
    subst K
    obtain ⟨D,hd,ld,_⟩ := neighbor_of_reachable (q.indexed H) (J.erase V)
      (mem_erase.mpr ⟨edge.ne.symm,yj⟩) r
    have dm := (mem_erase.mp hd).2
    exact (mem_erase.mp dm).1 (b.leaf own (mem_sdiff.mp (a.opposite_terminal hl)).1 step
      D (mem_erase.mp dm).2 ld)
  obtain ⟨Z,hz,vz,_⟩ := b.ordinals own hu vu
  obtain ⟨D,i,_⟩ := b.other own step
  have kd := (i.limited K (mem_erase.mp hk).2 vk).resolve_left nk
  have zd := (i.limited Z (mem_inter.mp hz).1 vz).resolve_left
    (fun eq => hl (eq ▸ (mem_inter.mp hz).2))
  have reg : K ∈ J ∩ q.ordinary := (zd.trans kd.symm) ▸ hz
  obtain ⟨X,hx,vx⟩ := a.stake_chord
  exact a.exclude_across hx vx reg vk nk yj
    (r.symm.mono (remaining_le (q.indexed_mono b.keeps) _)) edge

theorem AssignedMiss.pole_cut (a : q.AssignedMiss H T J e V L)
    (hx : x ∈ subtourLP n) (hl : L ∉ q.ordinary) (hu : U ∈ J ∩ q.ordinary)
    (vu : V ≠ U) : face x V L ≤ q.cutDeficit J + q.isolateMass J L := by
  have b := a.toArrowMiss.b
  have hb := (mem_filter.mp b.g.rel.1).1
  have vj := mem_inter.mp a.toArrowMiss.owner
  have vi : V ∉ q.isolates J := fun hi => (mem_sdiff.mp (mem_filter.mp hi).1).2 vj.2
  have eq : q.loadIn J L = q.bond q.F L V + q.isolateMass J L := by
    rw [loadIn,isolateMass,← sum_insert (f:=q.bond q.F L) vi]
    symm
    refine sum_subset (insert_subset vj.1 (fun W hw => (mem_sdiff.mp (mem_filter.mp hw).1).1)) ?_
    intro Y hy no
    obtain ⟨ne,ny⟩ := not_or.mp (mt mem_insert.mpr no)
    exact ite_eq_right (fun edge => ne (a.pole_link hl hu vu hy ny
      (q.indexed_le Subset.rfl edge)))
  have hcut := q.cut_at_child hx hb (mem_usable.mp a.toArrowMiss.usable_link).1
  have side := q.bond_le hx q.F L V
  rw [pairSum_comm] at side
  rw [face,sub_le_comm]
  exact le_min (by linarith only [q.cutDeficit_nn hb,
      isolateMass_nn (q:=q) (J:=J) (U:=L) hx]) (by linarith only [eq,hcut,side])

namespace MissBatch.Intervals
variable {M : q.MissBatch H T J} (A : M.Intervals)

def reversals := M.singles.filter fun V => A.atTip V ∈ q.ordinary
def poleTurns := M.singles \ A.reversals

theorem terminal_turn (hv : V ∈ A.poleTurns) : A.atTip V ∈ q.twoTerminals J := by
  obtain ⟨vs,nv⟩ := mem_sdiff.mp hv
  exact (M.assigned (A.member V vs)).opposite_terminal fun h => nv (mem_filter.mpr ⟨vs,h⟩)

theorem pole_turns_le : A.poleTurns.card ≤ 2 := by
  rw [← M.path.g.two]
  refine card_le_card_of_injOn A.atTip (fun _ hv => A.terminal_turn hv) ?_
  intro U hu V hv heq
  have u := A.arrow (mem_sdiff.mp hu).1
  have v := A.arrow (mem_sdiff.mp hv).1
  have edge : (q.indexed H).Adj (A.atTip V) U := heq ▸
    (show (q.indexed H).Adj (A.atTip U) U from u.adj.symm)
  exact M.path.leaf v.owner (mem_sdiff.mp (A.terminal_turn hv)).1 v.adj
    U (mem_inter.mp u.owner).1 edge

theorem tip_degree (hl : L ∈ J ∩ q.ordinary) :
    (A.reversals.filter fun V => A.atTip V = L).card ≤ 2 := by
  obtain ⟨lj,lo⟩ := mem_inter.mp hl
  rw [← q.ordinary_degree (mem_filter.mp M.path.g.rel.1).1 lj lo]
  refine card_le_card fun V hv => ?_
  obtain ⟨vr,h⟩ := mem_filter.mp hv
  have a := A.arrow (mem_filter.mp vr).1
  rw [← h]
  exact usable_symm (mem_inter.mp a.owner).1 a.usable_link

theorem tip_face (hx : x ∈ subtourLP n) (hv : V ∈ M.singles) : M.due V ≤ face x V (A.atTip V) := by
  have fee := A.payment V hv
  have h := (mem_inter.mp (M.sub (M.single_sub hv))).2
  unfold atTip
  linarith only [fee,surcharge_nn (x:=x) (M.tip (A.link V)),
    q.loss_nn hx (q.ordinary_final h)]

theorem pole_rate (hx : x ∈ subtourLP n) (hq : q.Full)
    (hd : ∀ V ∈ M.singles, ∃ U ∈ J ∩ q.ordinary, V ≠ U) (hv : V ∈ A.poleTurns) :
    M.rate V ≤ ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*q.cutDeficit J +
      M.singleFees (A.atTip V) := by
  obtain ⟨vs,nv⟩ := mem_sdiff.mp hv
  obtain ⟨U,hu,vu⟩ := hd V vs
  have a := M.assigned (A.member V vs)
  have hl : A.atTip V ∉ q.ordinary := fun h => nv (mem_filter.mpr ⟨vs,h⟩)
  have hcut := a.pole_cut hx hl hu vu
  have h := scaled (q.cutDeficit_nn (mem_filter.mp M.path.g.rel.1).1)
    (M.single_cap hx hq vs) ((A.tip_face hx vs).trans hcut)
  rw [← betaFacts.2.2.2.2.1] at h
  exact h.trans (add_le_add le_rfl (M.singleFees_le hx (A.atTip V)))

end MissBatch.Intervals
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.Intervals.pole_rate
