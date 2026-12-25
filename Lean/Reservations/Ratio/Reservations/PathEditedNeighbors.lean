import Reservations.PathMixedDecision
import Reservations.PathEndMass

/-! # Section 6.3, omitted neighboring witnesses with successor at the edit

If a tree neighbor has its successor at the edited vertex and is not
a bypass endpoint, every extra adjacency would shorten the bypass.
-/
noncomputable section
namespace Reservations.Bands.Residual.Shortest
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 2900000
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {J : Finset V} {u v w p r : V}

theorem chordless (s : Shortest G H J u) (h : Biconnected G J) (le : H ≤ G)
    (a : Interior G H J u w r)
    (d : Interior G H J w p u) (test : Testable G H J w p u)
    (ha : w ≠ s.a) (hb : w ≠ s.b)
    (hv : v ∈ J) (he : G.Adj w v) : v = p ∨ v = u := by
  refine or_iff_not_imp_left.mpr fun hp => ?_
  by_contra hn
  have hs := s.seg.split_pair s.link.ne s.center (mem_erase.mp s.left).1
    (mem_erase.mp s.right).1 (fun x hx => a.limited x (s.sub hx))
  have hV := s.confine h le hs.1 ha hb d.full d.different d.limited hv he
  have same := s.avoid_cross (mem_erase.mpr ⟨(mem_erase.mp a.flip.right.1).1,hs.1⟩)
    ha hb (mem_erase.mpr ⟨hn,hV⟩) he
  obtain ⟨X,hx,edge,re⟩ := neighbor_of_reachable H (J.erase w)
    (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨he.ne.symm,hv⟩⟩) (test v hv he hp).symm
  obtain ⟨hxw,hxj⟩ := mem_erase.mp (mem_erase.mp hx).2
  obtain rfl := (a.limited _ hxj edge).resolve_left hxw
  exact a.separated (same.trans (re.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))

end Reservations.Bands.Residual.Shortest

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

theorem EditJump.toward (z : q.EditJump H J U)
    (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t)
    (ho : p ∈ q.ordinary) (h : Interior R.graph (q.indexed H) J p V U)
    (test : Testable R.graph (q.indexed H) J p V U)
    (ha : p ≠ z.route.a) (hb : p ≠ z.route.b) :
    q.testCredit p V ≤ pairSum x U p - 1 := by
  have hs : q.neighbors p = {V,U} := by
    refine Subset.antisymm ?_ ?_
    · intro W hw
      rw [mem_insert,mem_singleton]
      exact z.route.chordless (mem_filter.mp hj).2 (q.indexed_le tree.sub) a h test ha hb
        (q.witness_neighbors tree.member h.inside ho hw) (q.neighbors_mem hw).2
    rw [← h.full]
    intro W hw
    obtain ⟨hm,adj,_⟩ := mem_usable.mp hw
    exact mem_filter.mpr ⟨q.blocks.sub _ tree.member hm,adj⟩
  have hh : q.loss p = cutSum x p - ∑ Z ∈ q.neighbors p, pairSum x p Z := rfl
  rw [hs,sum_pair h.different,pairSum_comm x p U] at hh
  rw [testCredit]
  linarith only [hh,R.child_excess hx (q.final_sub (q.ordinary_final ho))]

theorem HeavyDirections.one_way {T} (A : q.HeavyDirections J H T)
    (hp : p ∈ A.tests U) : U ∉ A.tests p := by
  intro hu
  obtain ⟨i,hi,oi,pi⟩ := A.held_mem.mp (mem_inter.mp hp).1
  obtain ⟨j,hj,oj,pj⟩ := A.held_mem.mp (mem_inter.mp hu).1
  have e : i = j := by
    apply Sym2.map.injective q.U_inj
    rw [A.actual i hi,A.actual j hj,oi,pi,oj,pj,Sym2.eq_swap]
  subst j
  exact (mem_usable.mp (q.options_sub (A.tests_sub U hp))).2.1.ne (oi.symm.trans oj)

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.EditJump.toward
