import Reservations.SoftNextClosedRing

/-! # A chord to the isolate forces one terminal to have just that direct neighbor -/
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

theorem missing_other (hk : K ∈ q.heavyClasses H J) (hm : M ∈ q.heavyClasses H J)
    (ne : K ≠ M) (hu : u ∈ K) (ho : u ∈ q.ordinary) (edge : R.graph.Adj u X) :
    ∃ p ∈ K ∩ q.terminals J, Disjoint (q.directList J p) M := by
  have k := g.local_pair hk
  have m := g.local_pair hm
  have separate := disjoint_left.mp (distinct_classes k.comp m.comp ne)
  let L := (J.erase u).erase X
  have sub : M ⊆ L := fun _ h => mem_erase.mpr
    ⟨fun e => g.xout hm (e ▸ h),mem_erase.mpr
      ⟨fun e => separate hu (e ▸ h),component_sub m.comp h⟩⟩
  have into {y} (hy : y ∈ K ∩ q.terminals J) : y ∈ L :=
    mem_erase.mpr ⟨fun e => g.xout hk (e ▸ (mem_inter.mp hy).1),mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp (mem_inter.mp hy).2).2 (e.symm ▸ ho),
       (mem_sdiff.mp (mem_inter.mp hy).2).1⟩⟩
  obtain ⟨p,hp,r,hr,_,no⟩ := k.chord_ends hu ho g.xj (g.xout hk) edge
  by_contra! bad
  obtain ⟨a,ha,am⟩ := not_disjoint_iff.mp (bad _ hp)
  obtain ⟨b,hb,bm⟩ := not_disjoint_iff.mp (bad _ hr)
  have ra : (remaining R.graph L).Adj p a :=
    ⟨(mem_usable.mp (mem_inter.mp ha).1).2.1,into hp,sub am⟩
  have rb : (remaining R.graph L).Adj r b :=
    ⟨(mem_usable.mp (mem_inter.mp hb).1).2.1,into hr,sub bm⟩
  have conn := (component_connected m.comp _ am _ bm).mono
    (remaining_le (q.indexed_le (g.hh.1.sub.trans (inter_subset_right.trans (q.block_sub J)))) _)
  exact no (ra.reachable.trans ((conn.mono (remaining_mono _ sub)).trans rb.reachable.symm))

theorem single_neighbour (hk : K ∈ q.heavyClasses H J) (hu : u ∈ K)
    (ho : u ∈ q.ordinary) (edge : R.graph.Adj u X) :
    ∃ p ∈ K ∩ q.terminals J, q.directList J p = {X} ∧ p ∉ q.marked J := by
  obtain ⟨M,ne,hm,eq⟩ := g.other_class hk
  obtain ⟨p,hp,dis⟩ := g.missing_other hk hm ne hu ho edge
  have k := g.local_pair hk
  have sub : q.directList J p ⊆ {X} := by
    intro y hy
    obtain ⟨yt,yk⟩ := mem_sdiff.mp (k.direct_out hp hy)
    exact mem_singleton.mpr (by_contra fun nx =>
      disjoint_left.mp dis hy ((g.partition eq (mem_sdiff.mp yt).1 nx).resolve_left yk))
  have e := eq_of_subset_of_card_le sub (by rw [card_singleton];exact k.direct_pos hp)
  refine ⟨p,hp,e,fun mark => ?_⟩
  have h := g.direct_count (mem_inter.mp hp).2
    (fun a => g.xout hk (a ▸ (mem_inter.mp hp).1))
  rw [e,card_singleton,(mem_filter.mp mark).2.2.2.1] at h
  omega

theorem center_off (hk : K ∈ q.heavyClasses H J) (hu : u ∈ K)
    (ho : u ∈ q.ordinary) (hw : w ∈ J) (wo : w ∈ q.ordinary)
    (wk : w ∉ K) (edge : R.graph.Adj u w) : False := by
  obtain ⟨two,sub⟩ := g.ordinary_cross hk hu ho hw wo wk edge
  obtain ⟨v,ev⟩ := g.at_center
  have vj := (q.indexed_local g.t.sub ev).2
  have vo : v ∈ q.ordinary := by
    by_contra n
    have mem := g.fresh (mem_sdiff.mpr ⟨vj,n⟩) ev.ne.symm ev.symm
      (fun e => q.isolated_out g.rel.1 g.hh.1.sub
        (q.vertices_of_adj (g.hh.1.sub.trans inter_subset_right) e).2 g.isolated)
    have := card_pos.mpr (show (q.terminalContacts H T J).Nonempty from ⟨_,mem⟩)
    have := g.contacts
    omega
  obtain ⟨p,hp,eq,no⟩ := g.single_neighbour (g.class_of vj ev.ne.symm)
    (cluster_self _ vj) vo (q.indexed_le (g.t.sub.trans (q.block_sub _)) ev.symm)
  have xp : X ∈ q.directList J p := by rw [eq];simp
  exact no (sub (usable_symm (mem_sdiff.mp (mem_inter.mp hp).2).1 (mem_inter.mp xp).1))

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.center_off
