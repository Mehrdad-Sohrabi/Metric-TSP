import Reservations.PathAdvanceSeriesRank
import Reservations.PathAdvanceSeriesCases

/-! # A two-rank payment outside the remaining integer profiles -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace Orientation
variable (o : q.Orientation H J)

def seriesFee (a : ℤ) (k d : ℕ) : ℝ :=
  (619610*(a:ℝ)+239220*k-258320-117000*d)/292000

def risk (S : Labels q.final.card) (d : ℕ) (w : ℝ) : Prop :=
  619610*q.spare H J + 239220*((q.heavyClasses H J).card:ℤ) - 258320 - 117000*d <
    292*(712*((q.heavyClasses H J).card:ℤ) + 1212*q.spare H J -
      144*(q.countedIsolates J w).card - 356*(q.uncountedHeavy J w).card -
      856*o.surplus S w - 282*o.rS S w)

theorem series_layer (g : q.Assignments J S) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (d : ℕ) (w : ℝ) (low : ¬ o.risk S d w) :
    1.212*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.138*rank (H ∪ S) (o.edges w)+
      seriesFee (q.spare H J) (q.heavyClasses H J).card d +
      (-0.356)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have iso : count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
    have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
        q.countedIsolates J w := by
      ext W
      simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
    rw [Paths.Graphic.count,eq]
  unfold risk surplus at low
  have h := (Int.cast_le (R:=ℝ)).mpr (le_of_not_gt low)
  rw [o.rB_eq hj.1 hh w,o.rS_eq g hj.1 hh w,iso,q.counted_total hj.1 hh w,seriesFee]
  push_cast at h ⊢
  linarith only [h]

end Orientation
namespace PriceRun
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)

theorem risk_restriction (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (b : q.BranchForest (B.heavy J) T J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (o : q.Orientation (B.heavy J) J) (g : q.Assignments J S)
    {w : ℝ} (bad : o.risk S (P.discounted J).card w) :
    q.spare (B.heavy J) J = 0 ∧ (q.heavyClasses (B.heavy J) J).card ≤ 9 ∧
    o.surplus S w = 0 ∧ (q.countedIsolates J w).card ≤ 1 ∧
    (q.uncountedHeavy J w).card ≤ 3 ∧
    ((q.heavyClasses (B.heavy J) J).card:ℤ)+(q.countedIsolates J w).card ≤ o.rS S w + 3 := by
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have r := o.R1 g b.rel.1 b.base hu (o.imageOK b.rel.1 b.base g w)
  have ch := P.discount_rank hx hq hs b zero o g hu
  have hd := P.discount_count hs b.rel.1 b.rel.2.1
  have ha := q.spare_nn b.rel.1 b.base (q.relevant_two b.rel)
  have t := Orientation.series_cases (k:=((q.heavyClasses (B.heavy J) J).card:ℤ))
    (d:=((P.discounted J).card:ℤ)) (m:=((q.countedIsolates J w).card:ℤ))
    (j:=((q.uncountedHeavy J w).card:ℤ)) (s:=o.rS S w)
    ha (by omega) (by omega) (by omega) (by omega) r.1 (by
      rw [add_comm (↑(q.heavyClasses (B.heavy J) J).card : ℤ)]
      exact r.2) ch bad
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.risk_restriction
