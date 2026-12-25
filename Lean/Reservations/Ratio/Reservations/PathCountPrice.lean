import Reservations.PathSaturatedPrice
import Reservations.PathInactivePrice
import Reservations.PathRows

/-!
# Section 6.4, decisions supported by the actual untested-edge count

Every skipped string contributes one unit to the cycle rank. The
orientation charges only non-grouped failures, and each selected chord
lies between two of the nontrivial heavy components. This gives an
explicit upper estimate on the outstanding active-block amount.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 4100000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem skip_eq_cycles (hj : q.relevant J) (hh : Forest H (q.heavyPool J)) :
    q.skipSlots H J = (q.cycles J:ℝ) := by
  have h := q.cycles_eq hj hh
  rw [skipSlots,ite_eq_left (q.relevant_two hj),q.skipped_eq_omitted hj.1 hh,
    poolOmitted,card_sdiff_of_subset hh.sub,show (q.heavyPool J).card - H.card = q.cycles J
      from by omega]

theorem untested_count (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    ((H \ q.trialEdges T J).card:ℝ) ≤ 2*(rankCost q J + q.skipSlots H J) := by
  have hr := q.rank_excess hj h.1 t hk
  have hm := q.missed_count hj.1 h t hk
  have ht := q.relevant_two hj
  rw [skip_eq_cycles hj h.1,rankCost]
  exact_mod_cast (by omega :
    (H \ q.trialEdges T J).card ≤ 2*((q.terminals J).card-2 + q.cycles J))

theorem OrientedBlock.untested_price (b : q.OrientedBlock J H T) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hj : q.relevant J) (h : q.First H J) (t : Forest T (q.blockEdges J))
    (hk : H ⊆ T) (hs : b.dirs.Saturated) (G : Edges n) :
    (b.bill G).beyond + (Column.f:ℝ)*(b.groupEdges.card:ℝ) ≤
      (Column.f:ℝ)*(2*(rankCost q J + q.skipSlots H J)) :=
  (b.not_tried hx hq hj.1 hs G).trans
    (mul_le_mul_of_nonneg_left (untested_count hj h t hk) Incidence.paperPolicy.nonneg)

theorem mark_cost_le (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    q.allMarks J ≤ (Paths.Price.lp:ℝ)*((q.marked J).card:ℝ) := by
  rw [allMarks,mul_sum,mul_comm (Paths.Price.lp:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hu => q.mark_ceiling hx hq hj hu

theorem rank_decomposition (q : Schedule R R.children) (H) (hj : q.relevant J) :
    rankCost q J = (q.spare H J:ℝ) + (q.isolates J).card +
      2*(((q.heavyClasses H J).card:ℝ)-1) := by
  rw [rankCost,Nat.cast_sub (q.relevant_two hj),spare]
  push_cast
  ring

def untestedRate : ℝ := (1+Paths.Global.T)*Column.f

theorem tariff_values : 0 ≤ cs ∧ 0 ≤ 1+Paths.Global.T ∧
    2*(Column.f:ℝ)+2*untestedRate ≤ 0.749 ∧
    (Paths.Price.lp:ℝ) ≤ 0.365 ∧
    1+2*untestedRate-(Column.R:ℝ) ≤ 0.256 ∧
    2*untestedRate-(Column.R:ℝ) ≤ -0.744 ∧
    1+cs+4*untestedRate-2*(Column.R:ℝ) ≤ -0.372 := by
  unfold untestedRate cs Paths.Global.T Paths.Price.T
  norm_num [Paths.Price.η,Paths.Price.lp,Column.R,Column.B,Column.f,Column.zeta,Column.v,
    Column.ell,Column.rho,Column.mu]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def groupsAt (J : Finset (Piece n)) : ℝ :=
  if h : J ∈ q.cyclic then ((A.blocks J h).groupEdges.card:ℝ) else 0

def countCost (J) :=
  0.749*q.skipSlots (B.heavy J) J + 0.365*((q.marked J).card:ℝ) + 0.256*((q.isolates J).card:ℝ) -
  0.744*(q.spare (B.heavy J) J:ℝ) - 0.372*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) -
  B.completionCap J - qE*q.hardLoss J - q.directBudget J - untestedRate*P.groupsAt A J

theorem counted (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.openCost A G J ≤ P.countCost A J := by
  have hb := (mem_filter.mp hj.1).1
  have h := P.order.priority hx hq J hb
  have hh := (A.blocks J hj.1).untested_price hx hq hj h
    (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb) (hsat J hj.1) G
  have hd : ((P.discounted J).card:ℝ) + 1 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast P.discount_count hs hj.1 hj.2.1
  have h₁ : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 h.1 (q.relevant_two hj))
  have h₂ : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  have h₃ : 0 ≤ q.skipSlots (B.heavy J) J :=
    ite_nonneg (Nat.cast_nonneg _) le_rfl
  obtain ⟨hc,ht,hz,hm,hp,ha,hk⟩ := tariff_values
  have hmark := mark_cost_le hx hq hj.1
  unfold allMarks markValue at hmark
  rw [openCost,gross,B.active_net hj.1 hj.2.1,credits,countCost,
    RegionalDirections.blockBill,dite_eq_left hj.1,groupsAt,dite_eq_left hj.1]
  rw [q.rank_decomposition (B.heavy J) hj] at hh ⊢
  unfold untestedRate at hz hp ha hk ⊢
  linarith only [mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_left hd hc,hmark,
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (q.marked J).card),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card),
    mul_le_mul_of_nonneg_right hz h₃,mul_le_mul_of_nonneg_right ha h₁,
    mul_le_mul_of_nonneg_right hk h₂]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.counted
