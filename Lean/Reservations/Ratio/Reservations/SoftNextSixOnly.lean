import Reservations.SoftNextNoFive

/-! # With one isolate, only the six-terminal comparison is still needed -/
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

theorem one_five_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (five : (q.terminals J).card = 5) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  obtain ⟨X,hX⟩ := card_eq_one.mp hi
  obtain ⟨hz,marks,cost,contacts⟩ := P.five_of_pos A G hx hq hs hf hsat hp hj hi five h
  have hk := (P.single_pair_of_pos A G hx hq hs hf hsat hp hj hi h).2.1
  have rel := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  have hb := (mem_filter.mp hj).1
  have g : q.FiveBlock (B.heavy J) (q.portion P.tree J) J X :=
    ⟨rel,P.order.priority hx hq J hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb,
      hX,five,hk,hz,marks,cost,contacts⟩
  exact g.impossible

theorem six_only_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (h : 0 < P.localGap A G J) :
    (q.terminals J).card = 6 ∧ (q.heavyClasses (B.heavy J) J).card = 2 ∧
      q.cycles J ≤ 3 ∧ 1 ≤ (q.marked J).card := by
  obtain ⟨st,rest⟩ := P.single_pair_of_pos A G hx hq hs hf hsat hp hj hi h
  exact ⟨st.resolve_left (fun five =>
    h.not_ge (P.one_five_paid A G hx hq hs hf hsat hp hj hi five)),rest⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.one_five_paid
#print axioms Reservations.Bands.Region.Schedule.PriceRun.six_only_of_pos
