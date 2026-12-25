import Reservations.SoftNextSixOnly

/-! # Every heavy component has two different terminal exits in a block with an isolate -/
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

def directEnds (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.terminals J \ q.isolates J).filter fun p => (q.directList J p).Nonempty

theorem exit_is_direct (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hk : K ∈ q.heavyClasses H J) (hu : u ∈ K) (hv : v ∈ J)
    (edge : (core R.graph J).Adj u v) (no : v ∉ K) : u ∈ q.directEnds J := by
  have hc := (mem_selected.mp hk).1
  have uj := component_sub hc hu
  have ut : u ∈ q.terminals J :=
    by_contra fun n => no (no_exit (q.ordinary_kept hj hh) hc hu n hv edge)
  have vt : v ∈ q.terminals J := by
    refine mem_sdiff.mpr ⟨hv,fun vo => no ?_⟩
    rw [component_eq hc hu]
    exact mem_cluster.mpr ⟨hv,(q.basis_join hh hj hv vo (mem_usable.mpr ⟨uj,edge.symm⟩)).symm⟩
  exact mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨ut,q.heavy_terminal_not_isolate hj hh hk hu ut⟩,v,mem_inter.mpr ⟨mem_usable.mpr ⟨hv,edge⟩,vt⟩⟩

theorem direct_exits (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hi : (q.isolates J).Nonempty) (hk : K ∈ q.heavyClasses H J) :
    2 ≤ (K ∩ q.directEnds J).card := by
  obtain ⟨X,hX⟩ := hi
  have xt := (mem_filter.mp hX).1
  have xj := (mem_sdiff.mp xt).1
  have out : X ∉ K := fun h => q.heavy_terminal_not_isolate hj.1 hh hk h xt hX
  have hc := (mem_selected.mp hk).1
  have sub : K ⊂ J := ⟨component_sub hc,fun h => out (h xj)⟩
  have bicon := (mem_filter.mp hj.1).2.core_biconnected
  obtain ⟨u,hu,v,hv,edge,no⟩ := cross_of_connected bicon.connected sub (component_nonempty hc)
  have first := exit_is_direct hj.1 hh hk hu hv edge no
  have sub' : K.erase u ⊂ J.erase u := ⟨erase_subset_erase _ (component_sub hc),
    fun bad => out (mem_erase.mp (bad (mem_erase.mpr ⟨fun (e : X = u) => out (e.symm ▸ hu),xj⟩))).2⟩
  have big := (q.heavy_class_two hj hh hk).trans
    (card_le_card (inter_subset_left : K ∩ q.terminals J ⊆ K))
  obtain ⟨a,ha,b,hb,edge',no'⟩ := cross_of_connected (bicon.erase u (component_sub hc hu))
    sub' (card_pos.mp (by rw [card_erase_of_mem hu];omega))
  have second := exit_is_direct hj.1 hh hk (mem_erase.mp ha).2 (mem_erase.mp hb).2 edge'
    (fun h => no' (mem_erase.mpr ⟨(mem_erase.mp hb).1,h⟩))
  exact one_lt_card.mpr ⟨a,mem_inter.mpr ⟨(mem_erase.mp ha).2,second⟩,u,
    mem_inter.mpr ⟨hu,first⟩,(mem_erase.mp ha).1⟩

theorem count_direct_exits (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hi : (q.isolates J).Nonempty) :
    2*(q.heavyClasses H J).card ≤ (q.directEnds J).card := by
  have hd : (↑(q.heavyClasses H J) : Set (Finset (Piece n))).PairwiseDisjoint
      (fun K => K ∩ q.directEnds J) := by
    intro K hK M hM ne
    exact (distinct_classes (mem_selected.mp hK).1
      (mem_selected.mp hM).1 ne).mono inter_subset_left inter_subset_left
  have sub : (q.heavyClasses H J).biUnion (fun K => K ∩ q.directEnds J) ⊆ q.directEnds J :=
    biUnion_subset.mpr fun _ _ => inter_subset_right
  have big := card_le_card sub
  rw [card_biUnion hd] at big
  have each := sum_le_sum (s:=q.heavyClasses H J) (fun _ h => direct_exits hj hh hi h)
  rw [sum_const,smul_eq_mul,mul_comm] at each
  exact each.trans big

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.count_direct_exits
