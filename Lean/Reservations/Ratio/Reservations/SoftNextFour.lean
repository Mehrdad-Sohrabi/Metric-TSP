import Reservations.SoftNextBipartite

/-! # The no-isolate comparison now needs only six and eight fully marked terminals -/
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

def simpleRemainder (J : Finset (Piece n)) :=
  (q.marked J).card = (q.terminals J).card ∧ q.cycles J = 0 ∧
   (((q.terminals J).card = 6 ∧ (q.heavyClasses (B.heavy J) J).card = 3 ∧
      P.terminalCount J ≤ 1 ∧ 7 ≤ P.failures J) ∨
    ((q.terminals J).card = 8 ∧ (q.heavyClasses (B.heavy J) J).card = 4 ∧
      P.terminalCount J = 0 ∧ P.failures J = 12))

theorem simple_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0) (h : 0 < P.localGap A G J) :
    P.simpleRemainder J := by
  obtain ⟨ht,shape⟩ := P.pairs_of_pos A G hx hq hs hf hsat hp hj hi h
  have hr := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).support.shape.focused.rel
  have hb := (mem_filter.mp hj).1
  have t := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  rcases shape with two|three|four
  · obtain ⟨hk,hm,hz,_,hl,h₃,_⟩ := two
    have he : (q.terminals J).card = 4 := by omega
    have g : q.PairBlock (B.heavy J) J := ⟨hr,P.order.priority hx hq J hb,hi,he.ge,ht⟩
    have hz₀ : q.cycles J = 0 := by
      have := g.four_even t keep he (by omega)
      omega
    exfalso
    rcases hm with h₁|h₁
    · have lim : P.failures J ≤ 3 := g.four_three_test t keep hz₀ he h₁.ge
      omega
    have lim : P.failures J = 0 := card_eq_zero.mpr
      (sdiff_eq_empty_iff_subset.mpr (g.four_trials t keep hz₀ he h₁))
    omega
  · unfold simpleRemainder
    omega
  unfold simpleRemainder
  omega

theorem no_isolate_paid_except (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0)
    (deny : ¬P.simpleRemainder J) : P.localGap A G J ≤ 0 :=
  le_of_not_gt fun h => deny (P.simple_of_pos A G hx hq hs hf hsat hp hj hi h)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.no_isolate_paid_except
