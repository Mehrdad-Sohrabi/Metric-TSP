import Reservations.PathTodayLiveSupport
import Reservations.PathLoneFee

/-!
# §6.7. The two end links of a single long string

On an unmarked block with no interior misses, a positive local gap
can remain only when both end links of a single string have failed.
We keep track of their distinct owners and terminal endpoints.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

structure Twin (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) : Prop where
  g : q.TwoPoles J
  single : (q.strings J).card = 1
  long : 2 ≤ (J ∩ q.ordinary).card
  base : Forest H (q.heavyPool J)
  tree : Forest T (q.blockEdges J)
  keeps : H ⊆ T
  failed : H \ q.trialEdges T J = H \ q.insideLinks J

structure TwinEnd (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U X : Piece n) : Prop where
  b : q.Twin H T J
  owner : U ∈ J ∩ q.ordinary
  terminal : X ∈ q.terminals J
  usable_link : X ∈ usable R.graph J U

namespace Twin
variable (b : q.Twin H T J)
include b

theorem zero : q.cycles J = 0 := by
  have := b.g.rank
  have := b.single
  omega

theorem ordinary_string : J ∩ q.ordinary ∈ q.strings J := by
  obtain ⟨A,ha⟩ := card_eq_one.mp b.single
  have he : (q.strings J).biUnion id = J ∩ q.ordinary := clusters_biUnion ..
  rw [ha,singleton_biUnion] at he
  rw [← he]
  exact ha.symm ▸ mem_singleton_self _

theorem full_basis : H = q.heavyPool J := by
  have h := q.cycles_eq b.g.rel b.base
  rw [b.zero,zero_add] at h
  exact eq_of_subset_of_card_le b.base.sub h.ge

theorem unique_end (hy : (Y,U) ∈ q.ends J (J ∩ q.ordinary))
    (hz : (Z,U) ∈ q.ends J (J ∩ q.ordinary)) : Y = Z := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends b.g.rel.1 (q.relevant_two b.g.rel) b.ordinary_string
  rw [he,mem_insert,mem_singleton] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact congrArg Prod.fst (hy.trans hz.symm)
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hy).symm).trans (congrArg Prod.snd hz))).elim
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hz).symm).trans (congrArg Prod.snd hy))).elim
  exact congrArg Prod.fst (hy.trans hz.symm)

theorem heavy_connected (hu : U ∈ J ∩ q.ordinary) (hx : X ∈ J) (hne : X ∉ q.isolates J) :
    (remaining (q.indexed H) J).Reachable U X := by
  have ha := b.ordinary_string
  by_cases ho : X ∈ q.ordinary
  · exact b.g.within b.base ha hu (mem_inter.mpr ⟨hx,ho⟩)
  have ht : X ∈ q.twoTerminals J := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,ho⟩,hne⟩
  obtain ⟨Y,hy,h₀⟩ := b.g.hits ha ht
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
  exact (b.g.within b.base ha hu hy).trans
    (q.basis_join b.base b.g.rel.1 h₁ h₂ (mem_usable.mpr ⟨hx,h₀⟩))

theorem ordinary_step (hu : U ∈ J ∩ q.ordinary) :
    ∃ V ∈ J ∩ q.ordinary, (core R.graph J).Adj U V := by
  have h : ({U} : Finset _) ⊂ J ∩ q.ordinary :=
    ⟨singleton_subset_iff.mpr hu,fun h => by
      have := card_le_card h
      rw [card_singleton] at this
      have := b.long
      omega⟩
  obtain ⟨A,ha,V,hv,he,_⟩ := cross_of_connected (component_connected b.ordinary_string)
    h (singleton_nonempty _)
  rw [mem_singleton] at ha
  exact ⟨_,hv,ha ▸ he⟩

theorem ends : ∃ U V X Y, q.TwinEnd H T J U X ∧ q.TwinEnd H T J V Y ∧ U ≠ V ∧ X ≠ Y := by
  obtain ⟨⟨U,X⟩,⟨V,Y⟩,ne,he⟩ := q.string_ends b.g.rel.1 (q.relevant_two b.g.rel) b.ordinary_string
  have hp := directed_mem.mp (show (U,X) ∈ q.ends J (J ∩ q.ordinary) from by rw [he];simp)
  have hr := directed_mem.mp (show (V,Y) ∈ q.ends J (J ∩ q.ordinary) from by rw [he];simp)
  have hx := mem_usable.mpr ⟨(mem_sdiff.mp hp.2.1).1,hp.2.2⟩
  have hy := mem_usable.mpr ⟨(mem_sdiff.mp hr.2.1).1,hr.2.2⟩
  refine ⟨U,V,X,Y,⟨b,hp.1,hp.2.1,hx⟩,⟨b,hr.1,hr.2.1,hy⟩,?_,ne⟩
  intro eq
  subst V
  obtain ⟨W,hw,he⟩ := b.ordinary_step hp.1
  have h : ({X,Y} : Finset _) = usable R.graph J U := by
    refine eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) ?_
    rw [card_pair (show X ≠ Y from ne),q.ordinary_degree (mem_filter.mp b.g.rel.1).1
      (mem_inter.mp hp.1).1 (mem_inter.mp hp.1).2]
  have hw' : W ∈ usable R.graph J U := mem_usable.mpr ⟨(mem_inter.mp hw).1,he⟩
  rw [← h,mem_insert,mem_singleton] at hw'
  rcases hw' with rfl|rfl
  · exact (mem_sdiff.mp hp.2.1).2 (mem_inter.mp hw).2
  exact (mem_sdiff.mp hr.2.1).2 (mem_inter.mp hw).2

end Twin

namespace TwinEnd
variable (a : q.TwinEnd H T J U X)
include a

theorem pole : X ∈ q.twoTerminals J :=
  twoTerminals_of_link a.terminal a.owner (mem_usable.mp a.usable_link).2

theorem adj : (q.indexed H).Adj U X := by
  rw [a.b.full_basis]
  exact q.ordinary_link a.b.g.rel.1 (mem_inter.mp a.owner).1 (mem_inter.mp a.owner).2 a.usable_link

theorem failed (he : e ∈ H) (heq : Sym2.map q.U e = s(U,X)) :
    e ∉ q.trialEdges T J := by
  have hn : e ∉ q.insideLinks J := by
    intro hi
    have hx : X ∈ Sym2.map q.U e := by rw [heq];simp
    obtain ⟨i,hie,hi'⟩ := Sym2.mem_map.mp hx
    exact (mem_sdiff.mp a.terminal).2 (hi' ▸ (mem_filter.mp hi).2 i hie)
  exact (mem_sdiff.mp (show e ∈ H \ q.trialEdges T J from by
    rw [a.b.failed]; exact mem_sdiff.mpr ⟨he,hn⟩)).2

theorem edge : ∃ e ∈ H \ q.trialEdges T J, Sym2.map q.U e = s(U,X) := by
  have h := a.adj
  obtain ⟨i,j,rfl,rfl,ha⟩ := h
  have he := (edgeGraph_adj.mp ha).1
  exact ⟨_,mem_sdiff.mpr ⟨he,a.failed he rfl⟩,rfl⟩

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Twin.ends
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.edge
