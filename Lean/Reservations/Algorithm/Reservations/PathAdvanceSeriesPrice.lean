import Reservations.PathAdvanceSeriesLayer
import Reservations.PathAdvanceEndAccounts

/-! # Extract a failing layer from any positive acyclic price -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace PriceRun
open Step Residual Route Paths.Search
open Reservations.Bands.Region.Schedule.Orientation (seriesFee)
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)
  (A : RegionalDirections B P.tree) (G : Edges n)

private theorem fee_limit (hs : D.Ordinary) (hj : q.relevant J)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card) :
    (Column.ell:ℝ)*seriesFee (q.spare (B.heavy J) J) (q.heavyClasses (B.heavy J) J).card
      (P.discounted J).card ≤
      0.61961*(q.spare (B.heavy J) J:ℝ) + 0.23922*((q.heavyClasses (B.heavy J) J).card:ℝ) -
        0.25832 - 0.117*((P.discounted J).card:ℝ) := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (P.discount_count hs hj.1 hj.2.1)
  have k := (Nat.cast_le (α:=ℝ)).mpr hk
  have a := (Int.cast_le (R:=ℝ)).mpr
    (q.spare_nn hj.1 (B.basis J (mem_filter.mp hj.1).1) (q.relevant_two hj))
  push_cast at h k a
  have nn : 0 ≤ seriesFee (q.spare (B.heavy J) J) (q.heavyClasses (B.heavy J) J).card
      (P.discounted J).card := by
    unfold seriesFee
    linarith only [k,h,a]
  have cap := mul_le_mul_of_nonneg_right
    (show (Column.ell:ℝ) ≤ 0.292 by norm_num [Column.ell]) nn
  unfold seriesFee at cap ⊢
  linarith only [cap]

theorem risk_layer (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (pos : 0 < P.localGap A G J) :
    ∃ (S : Labels q.final.card) (_ : q.Assignments J S)
      (o : q.Orientation (B.heavy J) J) (w : ℝ), o.risk S (P.discounted J).card w := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  obtain ⟨S,g,p,_,top,eq⟩ := maximal_assignments hj
  refine ⟨S,g,?_⟩
  by_contra! no
  have paid := Orientation.affine_integral hx hq hj b.base (B.best _ hb) g 1.212 (-0.356)
    (seriesFee (q.spare (B.heavy J) J) (q.heavyClasses (B.heavy J) J).card (P.discounted J).card)
    (fun o w => o.series_layer g hj b.base _ w (no o w))
  rw [← eq] at paid
  have stars : (∑ W ∈ q.isolates J \ q.marked J, C.combined W) ≤
      ∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => le_min
      (C.combined_cap (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W))
      (C.combined_peak (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W))
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  have splitMarks := sum_inter_add_sum_sdiff (q.marked J) (q.isolates J) (q.height J)
  rw [inter_comm] at splitMarks
  have rate := C.marked_rates zero hx hq
  have ledger := P.discount_ledger A G N hx hq hs hsat
  have loss := C.loss_reserve zero hx hq
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J) C.combined] at rate
  unfold BlockTrees.completionCap at ledger
  unfold endHeight at loss
  linarith only [rate,ledger,loss,pool,paid,splitMarks,stars,C.mixed_height hx hq,
    C.unused_nn hx hq,P.fee_limit hs hj hk,pos]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.risk_layer
