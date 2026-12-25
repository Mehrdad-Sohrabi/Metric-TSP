import Reservations.SoftNextStrict

/-! # Closing the full comparison on blocks with exactly one isolated terminal -/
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

theorem six_frame_exists (hj : q.relevant J) (h : q.First H J) (hi : (q.isolates J).card = 1)
    (six : (q.terminals J).card = 6) (two : (q.heavyClasses H J).card = 2)
    (marks : (q.marked J).card = 6) : ∃ K M X, q.SixBlock H J K M X := by
  obtain ⟨X,iso⟩ := card_eq_one.mp hi
  have := q.class_pairs_count hj h.1
  obtain ⟨K,hk⟩ := card_pos.mp (show 0 < (q.pairClasses H J).card by omega)
  have k : q.LocalPair H J K := ⟨hj,h.1,hk,by omega⟩
  have all := (eq_of_subset_of_card_le (q.mark_terminal_base J) (by omega)).ge
  obtain ⟨A,M,ne,eq⟩ := card_eq_two.mp two
  have hc := k.class_mem
  rw [eq,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl
  · exact ⟨_,_,X,k,(by rw [eq];exact mem_insert_of_mem (mem_singleton_self M)),eq,ne,iso,six,all⟩
  exact ⟨_,A,X,k,(by rw [eq];exact mem_insert_self _ _),eq.trans (pair_comm ..),ne.symm,
    iso,six,all⟩

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem one_isolate_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) : P.localGap A G J ≤ 0 := by
  by_contra! h
  obtain ⟨six,two,marks,_,_,cost,one,_⟩ := P.six_marked_of_pos A G hx hq hs hf hsat hp hj hi h
  have rel := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  have hb := (mem_filter.mp hj).1
  have HH := P.order.priority hx hq J hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  obtain ⟨K,M,X,g⟩ := six_frame_exists rel HH hi six two marks
  have strict := g.strict HH ht keep one
  have eq := P.dense_eq hx hq rel A
  rw [six,hi,two] at eq
  have count := q.completion_count hj HH.1 ht keep
  rw [hi,two] at count
  unfold failures dense innerFailures terminalCount at *
  omega

theorem many_isolates_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (h : 0 < P.localGap A G J) : 2 ≤ (q.isolates J).card := by
  have h0 : (q.isolates J).card ≠ 0 := fun hi =>
    h.not_ge (P.no_isolates_paid A G hx hq hs hf hsat hp hj hi)
  have h1 : (q.isolates J).card ≠ 1 := fun hi =>
    h.not_ge (P.one_isolate_paid A G hx hq hs hf hsat hp hj hi)
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.one_isolate_paid
#print axioms Reservations.Bands.Region.Schedule.PriceRun.many_isolates_of_pos
