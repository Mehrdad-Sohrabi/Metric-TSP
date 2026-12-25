import Reservations.PathAdvanceMarkedRates

/-! # Unmarked and discounted ends in an acyclic shortfall -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}

theorem isolate_height (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    0.141*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
      ∑ W ∈ q.isolates J ∩ q.marked J, q.height J W := by
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun W hw => ?_
  obtain ⟨wi,wm⟩ := mem_inter.mp hw
  rw [height,ite_eq_left wm,ite_eq_left (show q.active J ∧ q.isolate J W from
    ⟨hj.2.1,(mem_filter.mp wi).2⟩),le_div_iff₀ (by norm_num : (0:ℝ) < 1.25)]
  have h := q.mark_eq W (usable R.graph J W)
  have bounds : 0.230 ≤ Schedule.D₀ ∧
      0.77*2*Incidence.paperPolicy.θ ≤ (Column.R:ℝ) ∧ 0.77 ≤ (Paths.Price.ν:ℝ) := by
    norm_num [Schedule.D₀,Incidence.paperPolicy,Column.theta,Column.f,Column.R,Column.B,
      Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,Column.v,Column.zeta,Column.mu,Column.rho]
  linarith only [h,bounds.1,mul_le_mul_of_nonneg_right bounds.2.1 (mem_filter.mp wm).2.2.2.2.le,
    mul_le_mul_of_nonneg_right bounds.2.2 (q.mark_delta hx hq hj.1 wm).le]

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def endAccount (J : Finset (Piece n)) : Prop :=
  31461*q.spare (B.heavy J) J + 23922*((q.heavyClasses (B.heavy J) J).card:ℤ) +
      4681*(q.isolates J ∩ q.marked J).card <
    25832 + 11700*((P.discounted J).card:ℤ) + 7651*(q.marked J \ q.isolates J).card

theorem end_ledger (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card) :
    P.localGap A G J + 0.31461*(q.spare (B.heavy J) J:ℝ) +
      0.23922*((q.heavyClasses (B.heavy J) J).card:ℝ) +
      0.04681*((q.isolates J ∩ q.marked J).card:ℝ) ≤
    0.25832 + 0.117*((P.discounted J).card:ℝ) +
      0.07651*((q.marked J \ q.isolates J).card:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  linarith only [pool,P.discount_ledger A G N hx hq hs hsat,C.marked_rates zero hx hq,
    C.end_forest hx hq many,C.loss_reserve zero hx hq,C.unused_nn hx hq,
    isolate_height hx hq hj,end_height_cap hx hq hj,
    Nat.cast_nonneg (α:=ℝ) (q.marked J \ q.isolates J).card,
    Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card]

theorem end_account (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (pos : 0 < P.localGap A G J) : P.endAccount J := by
  unfold endAccount
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast
  linarith only [pos,P.end_ledger A G hx hq hs hsat hj zero many]

theorem end_account_restriction (acc : P.endAccount J) :
    23810*q.spare (B.heavy J) J + 8620*((q.heavyClasses (B.heavy J) J).card:ℤ) +
        4681*(q.isolates J ∩ q.marked J).card <
      25832 + 11700*((P.discounted J).card:ℤ) := by
  have non := card_le_card (sdiff_subset_sdiff (q.mark_terminal_base J)
    (show q.isolates J ⊆ q.isolates J from Subset.rfl))
  have sub : q.isolates J ⊆ q.terminals J := filter_subset _ _
  rw [card_sdiff_of_subset sub] at non
  have lim := card_le_card sub
  unfold endAccount spare at *
  omega

theorem undiscounted_ends (acc : P.endAccount J)
    (ha : 0 ≤ q.spare (B.heavy J) J) (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (hd : (P.discounted J).card = 0) :
    q.spare (B.heavy J) J = 0 ∧ (q.heavyClasses (B.heavy J) J).card = 2 ∧
    ((q.marked J \ q.isolates J).card = 3 ∧ (q.isolates J ∩ q.marked J).card = 0 ∨
     (q.marked J \ q.isolates J).card = 4 ∧ (q.isolates J ∩ q.marked J).card ≤ 1) := by
  have reduced := P.end_account_restriction acc
  have non := card_le_card (sdiff_subset_sdiff (q.mark_terminal_base J)
    (show q.isolates J ⊆ q.isolates J from Subset.rfl))
  have sub : q.isolates J ⊆ q.terminals J := filter_subset _ _
  rw [card_sdiff_of_subset sub] at non
  have lim := card_le_card sub
  unfold endAccount at acc
  unfold spare at *
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.end_account
#print axioms Reservations.Bands.Region.Schedule.PriceRun.undiscounted_ends
