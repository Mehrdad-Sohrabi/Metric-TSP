import Reservations.SoftNextFourMarks

/-! # Both orientations of the final crossing have a bypass -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {X : Piece n}
namespace FiveBlock
variable (g : q.FiveBlock H T J X)
include g

theorem impossible : False := by
  obtain ⟨_,u,uj,uo,edge⟩ := g.many_marks
  let K := cluster (q.indexed H) J u
  have hk : K ∈ q.heavyClasses H J := g.class_of uj (g.no_x uo)
  obtain ⟨M,ne,hm,eq⟩ := g.other_class hk
  obtain ⟨p,hp,single,np⟩ := g.single_neighbour hk (cluster_self _ uj) uo edge
  have k := g.local_pair hk
  have m := g.local_pair hm
  have ds := disjoint_left.mp (distinct_classes k.comp m.comp ne)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((K ∩ q.terminals J).erase p).card by
    rw [card_erase_of_mem hp,k.two];decide)
  obtain ⟨rp,hr⟩ := mem_erase.mp hr
  have common := fun a (ha : a ∈ M ∩ q.terminals J) =>
    g.common_neighbours hk hm ne hp single np hr rp ha
  obtain ⟨v,hv,w,hw,vw⟩ := g.cross_link hk hm ne eq
  have E := q.indexed_le (g.t.sub.trans (q.block_sub _)) vw
  have vj := component_sub k.comp hv
  have wj := component_sub m.comp hw
  let L := (J.erase v).erase w
  have xl : X ∈ L := mem_erase.mpr
    ⟨fun e => g.xout hm (e.symm ▸ hw),mem_erase.mpr ⟨fun e => g.xout hk (e.symm ▸ hv),g.xj⟩⟩
  by_cases vo : v ∈ q.ordinary
  · apply k.chord_split hv vo wj (fun h => ds h hw) E hp hr rp.symm
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((M ∩ q.terminals J).erase w).card by
      by_cases ww : w ∈ M ∩ q.terminals J
      · rw [card_erase_of_mem ww,m.two];decide
      rw [erase_eq_of_notMem ww,m.two];decide)
    obtain ⟨aw,ha⟩ := mem_erase.mp ha
    have inL {y} (hy : y ∈ q.terminals J) (nw : y ≠ w) : y ∈ L :=
      mem_erase.mpr ⟨nw,mem_erase.mpr
        ⟨fun e => (mem_sdiff.mp hy).2 (e.symm ▸ vo),(mem_sdiff.mp hy).1⟩⟩
    have al := inL (mem_inter.mp ha).2 aw
    have pl := inL (mem_inter.mp hp).2 (fun e => ds (mem_inter.mp hp).1 (e.symm ▸ hw))
    have rl := inL (mem_inter.mp hr).2 (fun e => ds (mem_inter.mp hr).1 (e.symm ▸ hw))
    have xdir : X ∈ q.directList J p := by rw [single];simp
    have px : (remaining R.graph L).Adj p X :=
      ⟨(mem_usable.mp (mem_inter.mp xdir).1).2.1,pl,xl⟩
    have xa : (remaining R.graph L).Adj X a := ⟨(common a ha).1.symm,xl,al⟩
    have ar : (remaining R.graph L).Adj a r := ⟨(common a ha).2,al,rl⟩
    exact px.reachable.trans (xa.reachable.trans ar.reachable)
  have wo := (g.cross_ends hk hm ne hv hw vw (mem_sdiff.mpr ⟨vj,vo⟩)).1
  obtain ⟨a,ha,b,hb,_,no⟩ := m.chord_ends hw wo vj (ds hv) E.symm
  rw [erase_right_comm] at no
  have join {y} (hy : y ∈ M ∩ q.terminals J) : (remaining R.graph L).Adj y X :=
    ⟨(common _ hy).1,mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp (mem_inter.mp hy).2).2 (e.symm ▸ wo),mem_erase.mpr
        ⟨fun e => ds hv (e ▸ (mem_inter.mp hy).1),component_sub m.comp (mem_inter.mp hy).1⟩⟩,xl⟩
  exact no ((join ha).reachable.trans (join hb).reachable.symm)

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.impossible
