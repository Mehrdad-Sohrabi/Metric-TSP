import Reservations.CloudKruskalTransport
import Reservations.PathTodayClassDebit

/-! # Ordinary losses released by the selected rim edges

A positive second incidence requires two held links, including an
untested terminal edge. Removing the selected rim therefore releases
its source. A fixed representative releases the same source because
both rim edges were tested.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
namespace HeavyDirections
variable {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem holds_all (hj : q.relevant J) (hu : U ∈ J ∩ q.ordinary)
    (two : 2 ≤ (E.held U).card) (he : e ∈ q.heavyPool J)
    (hit : U ∈ Sym2.map q.U e) : e ∈ F := by
  have all := eq_of_subset_of_card_le (E.held_sub U)
    ((q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2).le.trans two)
  obtain ⟨V,h⟩ := Sym2.mem_iff_exists.mp hit
  have adj : (q.indexed (q.heavyPool J)).Adj U V := by
    induction e using Sym2.ind with
    | _ i j =>
      have a := q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,(q.pool_ends he).1⟩)
      change s(q.U i,q.U j) = s(U,V) at h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a
      exact a.symm
  have held : V ∈ E.held U := by rw [all];exact q.indexed_pool_core hj.1 adj
  obtain ⟨f,hf,hu',hv'⟩ := E.held_mem.mp held
  have eq : e = f := Sym2.map.injective q.U_inj (by rw [h,E.actual f hf,hu',hv'])
  exact eq.symm ▸ hf

namespace Transfer
variable (g : D.Transfer E) {C : q.CycleSet J}
include g

theorem failed_terminal (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hu : U ∈ C.interior) (hv : V ∈ E.untested U) : V ∈ q.terminals J := by
  have hm := E.held_sub U (mem_sdiff.mp hv).1
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
  refine E.external g.basis.sub he fun hi => ?_
  have hh := q.no_internal_cycle hj h hi
  have he' : e ∈ q.innerMiss H T J :=
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hi⟩,g.failed _ (mem_inter.mpr ⟨he,hh⟩) hv⟩
  exact C.no_inner_adj hj.1 h.1 t hk hu hm ((E.held_index g.basis.sub he _).mpr he')

theorem charged_rim (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hu : U ∈ C.interior) (huA : U ∈ A) (hp : 0 < E.charged U) :
    U ∈ q.stringOrdEnds J A ∧ 2 ≤ (E.held U).card ∧
    ∃ e ∈ q.rimLinks J A, e ∉ q.trialEdges T J ∧ U ∈ Sym2.map q.U e := by
  have spent : 0 < E.spent U := by
    rw [charged] at hp
    split at hp
    · exact (lt_irrefl _ hp).elim
    exact hp
  obtain ⟨two,V,hv⟩ := spent_pos_held hx (C.in_subset hu) spent
  have terminal := g.failed_terminal hj h t hk hu hv
  have endV : (U,V) ∈ q.ends J A :=
    directed_mem.mpr ⟨huA,terminal,(mem_usable.mp (E.held_sub U (mem_sdiff.mp hv).1)).2⟩
  refine ⟨mem_image.mpr ⟨(U,V),endV,rfl⟩,two,?_⟩
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
  refine ⟨e,at_rim (E:=E) g.basis.sub he huA (mem_sdiff.mp terminal).2,?_,?_⟩
  · intro hit
    have hh := tree_fixed_of_pool h.1 t hk (mem_filter.mp hit).1 (g.basis.sub he)
    exact g.failed e (mem_inter.mpr ⟨he,hh⟩) hv hit
  rw [E.actual e he]
  exact Sym2.mem_mk_left _ _

theorem dropped_end (L : q.RimSelection J T) (hx : x ∈ subtourLP n)
    (hj : q.relevant J) (h : q.First H J) (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (ha : A ∈ q.strings J) (inside : A ⊆ C.interior)
    (paid : L.pick A ∈ (L.E \ F) ∪ L.fixed) : E.charged (L.source A) ≤ 0 := by
  obtain ⟨w,hw,eq⟩ := mem_image.mp (L.endpoint A ha)
  have hs : L.source A ∈ A := eq ▸ (directed_mem.mp hw).1
  by_contra! pos
  obtain ⟨_,two,e,he,ht,hit⟩ := g.charged_rim hx hj h t hk (inside hs) hs pos
  rcases mem_union.mp paid with out|fixed
  · exact (mem_sdiff.mp out).2 (holds_all hj (C.in_subset (inside hs)) two
      (L.E_sub (L.pick_mem ha)) (L.touches A ha e he ht hit))
  exact L.untested A ha e he ht (mem_inter.mp fixed).2

end Transfer
end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Transfer.dropped_end
