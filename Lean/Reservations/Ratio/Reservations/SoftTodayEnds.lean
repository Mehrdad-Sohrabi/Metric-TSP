import Reservations.SoftTodayExtremeTest

/-!
# Counting distinct successful end tests

Two distinct extreme terminals exist in a spanning heavy tree. A
terminal which does not have a mark is counted only as an exception.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H : Labels q.final.card} {p t : Piece n} {e : Label q.final.card}

theorem endTrial.unique (h : q.endTrial H J p e) (h' : q.endTrial H J t e)
    (hp : p ∈ q.terminals J) : p = t := by
  obtain ⟨_,u,_,eq⟩ := h
  obtain ⟨_,v,hv,eq'⟩ := h'
  rcases Sym2.eq_iff.mp (eq.symm.trans eq') with he|he
  · exact he.2
  exact ((mem_sdiff.mp hp).2 (he.2.symm ▸ (q.options_mem.mp hv).2.1)).elim

theorem endTrial.mem (h : q.endTrial H J p e) (hp : p ∈ q.terminals J) :
    e ∈ (H \ q.insideLinks J) ∩ q.trialEdges H J := by
  obtain ⟨he,u,hu,eq⟩ := h
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,mem_filter.mpr ⟨he,u,p,hu,eq⟩⟩
  intro hin
  apply (mem_sdiff.mp hp).2
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk] at eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2 ▸ (mem_inter.mp (q.inside_end hin).2).2
    exact h.1 ▸ (mem_inter.mp (q.inside_end hin).1).2

theorem two_end_tests (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card) :
    2 ≤ ((H \ q.insideLinks J) ∩ q.trialEdges H J).card + (q.terminals J \ q.marked J).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (q.terminals J).card by omega)
  obtain ⟨p,hp,_,tp⟩ := extreme_terminal hj hh ht hn hx
  obtain ⟨t,ht',ne,tt⟩ := extreme_terminal hj hh ht hn hp
  let D := ({p,t} : Finset (Piece n))
  have ext (v) (hv : v ∈ D) :
      v ∈ q.terminals J ∧ (v ∈ q.marked J → ∃ e, q.endTrial H J v e) := by
    rcases mem_insert.mp hv with rfl|he
    · exact ⟨hp,tp⟩
    rw [mem_singleton.mp he]
    exact ⟨ht',tt⟩
  have paid (v) (hv : v ∈ D ∩ q.marked J) : ∃ e, q.endTrial H J v e :=
    (ext _ (mem_inter.mp hv).1).2 (mem_inter.mp hv).2
  obtain ⟨i,_⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 (mem_sdiff.mp hp).1)
  have : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! pick chosen using paid
  have inj : Set.InjOn pick ↑(D ∩ q.marked J : Finset (Piece n)) := by
    intro i hi j hj eq
    have he := chosen j hj
    rw [← eq] at he
    exact (chosen _ hi).unique he (ext _ (mem_inter.mp hi).1).1
  have small : (D ∩ q.marked J).image pick ⊆ (H \ q.insideLinks J) ∩ q.trialEdges H J := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (chosen _ hv).mem (ext _ (mem_inter.mp hv).1).1
  have m := card_le_card small
  rw [card_image_of_injOn inj] at m
  have n := card_le_card (show D \ q.marked J ⊆ q.terminals J \ q.marked J from
    fun i hi => mem_sdiff.mpr ⟨(ext _ (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩)
  have h := card_sdiff_add_card_inter D (q.marked J)
  have hd : D.card = 2 := card_pair ne.symm
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.two_end_tests
