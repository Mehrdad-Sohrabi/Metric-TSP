import Reservations.PathLoneFee

/-!
# Complete payment for three terminals and one isolate
This includes all cycle ranks, marks, failed-edge directions and
completion sizes. Only the simultaneous pressure and bridge allowances
are used, including the occurrence charge at the end of a segment.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W C X : Piece n}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem lone_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (b : q.Lone (B.heavy J) (q.portion P.tree J) J C W U X)
    (hc : B.completionCap J < 1) :
    P.remainingPrice A G J ≤ q.bridgeCreditAt J := by
  have g := b.L.triad
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hf : B.prescribedLoss J ≤ P.baseBill A G J + (face x U X - surcharge x X) := by
    rw [baseBill,RegionalDirections.blockBill,dite_eq_left hj.1,BlockTrees.prescribedLoss]
    exact b.prescribed _ G hx hq (hsat J hj.1)
  have he := P.single_price A G hx hq hs b.L hf
  have hn := mul_nonneg qe_nonneg (q.hard_nn hx J)
  have h₀ := q.raw_deficit hx hq hj.1 b.owner b.usable_link
  have h₁ : q.loss U ≤ q.hardLoss J := by
    rw [q.hard_eq hj,blockLosses]
    exact single_le_sum (f:=q.loss)
      (fun _ h => q.loss_nn hx (q.ordinary_final (mem_inter.mp h).2)) b.owner
  have hf' : P.remainingPrice A G J + B.completionCap J + ((Column.R:ℝ)-1) ≤
      (1+Paths.Global.T)*Column.f := by
    linarith only [he,hn,mul_le_mul_of_nonneg_left h₀ tariff_values.2.1,
      mul_le_mul_of_nonneg_left h₁ tariff_values.2.1]
  obtain ⟨Z,I,s⟩ := b.segment
  have hd := b.covered hx (B:=B) rfl hc
  have ha := b.lone_face hx s
  have he' : P.remainingPrice A G J + B.completionCap J + ((Column.R:ℝ)-1) ≤
      (1+Paths.Global.T)*(B.completionCap J+(cutSum x Z-2)/2) := by
    linarith only [he,hn,mul_le_mul_of_nonneg_left hd tariff_values.2.1,
      mul_le_mul_of_nonneg_left ha tariff_values.2.1,
      mul_nonneg tariff_values.2.1 (surcharge_nn (x:=x) X)]
  have hp : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  exact (end_allocation hp (R.child_excess hx (q.final_sub (q.blocks.sub _ hb s.tip)))
    hf' he').trans (g.bridge_at hx b.L.single s.tip)

theorem triad_complete (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hf : A.funded S.book) (g : q.Triad J) :
    P.remainingPrice A G J ≤ q.bridgeCreditAt J := by
  by_cases h : P.bridgeException J
  · obtain ⟨hm,_,hF,hc⟩ := h
    have hb := (mem_filter.mp g.rel.1).1
    obtain ⟨C,W,L⟩ := g.attach hm (B.basis _ hb) (q.portion_forest A.tree hb)
      (B.fixed_on A.extendsFixed hb)
    obtain ⟨U,X,b⟩ := L.lone hF
    exact P.lone_price A G hx hq hs hsat b
      (by linarith only [hc,mul_nonneg qe_nonneg (q.hard_nn hx J)])
  exact P.triad_bridge A G hx hq hs hsat hf g h

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.triad_complete
