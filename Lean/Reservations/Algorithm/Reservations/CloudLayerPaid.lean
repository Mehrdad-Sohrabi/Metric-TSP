import Reservations.CloudLayerPayment
import Reservations.CloudDiscount
import Reservations.PathAdvanceSeriesPrice

/-! # Paying every acyclic layer under the strengthened discount count

The strengthened count is used only on risk layers. A single such
layer fixes the block profile, then the sharper integral bounds *all*
layers for the chosen assignment. -/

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
open Reservations.Bands.Region.Schedule.Orientation (strongLayers endFunds feeProfile risk_profile)
variable {B : q.BlockTrees} {D : q.PriceSeed} (P : PriceRun D B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem first_fee_profile (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (b : q.BranchForest (B.heavy J) T J) (zero : q.cycles J = 0)
    (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (strong : strongLayers q (B.heavy J) J (P.discounted J).card)
    (pos : 0 < P.localGap A G J) :
    q.spare (B.heavy J) J = 0 ∧
    ∃ fee : ℤ, feeProfile (q.heavyClasses (B.heavy J) J).card (P.discounted J).card fee := by
  have hd : 1 ≤ ((P.discounted J).card:ℤ) := by
    by_contra! low
    have h := P.acyclic_gap A G hx hq hs hsat b.rel zero many hk
    rw [show (P.discounted J).card = 0 by omega,Nat.cast_zero,mul_zero] at h
    exact pos.not_ge h
  obtain ⟨S,g,o,w,bad⟩ := P.risk_layer A G hx hq hs hsat b.rel zero hk pos
  have count := strong S g o w bad
  obtain ⟨ha,ke,tight,_,_,_⟩ := P.risk_restriction hx hq hs b zero many hk o g bad
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have r := (o.R1 g b.rel.1 b.base hu (o.imageOK b.rel.1 b.base g w)).2
  simp only [ha,tight,mul_zero,sub_zero,add_zero] at r
  unfold Orientation.risk at bad
  simp only [ha,tight,mul_zero,sub_zero,add_zero,zero_add] at bad
  exact ⟨ha,risk_profile (by omega) (by omega) hd (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) r count bad⟩

theorem paid_across_layers (hx : x ∈ subtourLP n) (hq : q.Full) (hs : D.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (zero : q.cycles J = 0)
    (many : 3 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (strong : ∀ (S : Labels q.final.card) (_ : q.Assignments J S)
      (o : q.Orientation (B.heavy J) J) (w : ℝ), o.risk S (P.discounted J).card w →
        3*((P.discounted J).card:ℤ) + 4 ≤ 2*((q.heavyClasses (B.heavy J) J).card:ℤ) +
          (q.countedIsolates J w).card + (q.uncountedHeavy J w).card) :
    P.localGap A G J ≤ 0 := by
  by_contra! pos
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  have two : 2 ≤ (q.isolates J \ q.marked J).card := by omega
  obtain ⟨ha,fee,shape⟩ := P.first_fee_profile A G hx hq hs hsat b zero two hk strong pos
  obtain ⟨N⟩ := b.has_batch
  obtain ⟨C⟩ := N.has_trace
  have pool : (∑ V ∈ J \ q.isolates J, unitVa x V) ≤ q.bridgeCreditAt J := by
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩)]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hv _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ hb hv)
  have rate := C.marked_rates zero hx hq
  have ledger := P.precise_discount_ledger A G N hx hq hs hsat
  rw [ha,Int.cast_zero] at rate ledger
  have paid := C.profile_payment zero hx hq two ha shape strong
  unfold endFunds at paid
  have k := (Nat.cast_le (α:=ℝ)).mpr hk
  push_cast at k
  linarith only [pos,paid,rate,ledger,pool,k,Nat.cast_nonneg (α:=ℝ) (P.discounted J).card]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.paid_across_layers
