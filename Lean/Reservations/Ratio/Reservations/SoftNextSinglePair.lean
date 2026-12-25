import Reservations.SoftNextLeafCost

/-! # A single isolate with only one further heavy component is fully paid -/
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
namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem one_four_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (four : (q.terminals J).card = 4) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  obtain ⟨_,hz,F,_,L⟩ := P.four_of_pos A G hx hq hs hf hsat hp hj hi four h
  have small := (P.single_of_pos A G hx hq hs hf hsat hp hj hi h).1
  have hk : (q.heavyClasses (B.heavy J) J).card = 1 := by omega
  have rel := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  have hb := (mem_filter.mp hj).1
  have hh := P.order.priority hx hq J hb
  have ht := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  have few : (q.unbroken (B.heavy J) J).card ≤ 2 := by
    rw [q.unbroken_count rel hh.1 ht keep,four,hi,hk]
  have count := P.all_terminal_joint A hx hq rel (fun _ h' =>
    (q.circuit J).all_large_or_leaf rel hh (by omega) L few h')
  rw [four,hi,hk,hz,F] at count
  omega

theorem single_pair_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (h : 0 < P.localGap A G J) :
    ((q.terminals J).card = 5 ∨ (q.terminals J).card = 6) ∧
    (q.heavyClasses (B.heavy J) J).card = 2 ∧ q.cycles J ≤ 3 ∧ 1 ≤ (q.marked J).card := by
  obtain ⟨s,rest⟩ := P.single_of_pos A G hx hq hs hf hsat hp hj hi h
  rcases s with ⟨four,_⟩|⟨t,k⟩
  · exact (h.not_ge (P.one_four_paid A G hx hq hs hf hsat hp hj hi four)).elim
  exact ⟨t,k,rest⟩

theorem one_class_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1)
    (hk : (q.heavyClasses (B.heavy J) J).card ≤ 1) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have := (P.single_pair_of_pos A G hx hq hs hf hsat hp hj hi h).2.1
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.single_pair_of_pos
#print axioms Reservations.Bands.Region.Schedule.PriceRun.one_class_paid
