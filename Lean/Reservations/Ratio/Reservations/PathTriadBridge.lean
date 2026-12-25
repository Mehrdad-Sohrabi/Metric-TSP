import Reservations.PathTriadEnds
import Reservations.PathTriadPremium

/-!
# The bridge allowance pays both failed directions
After the incidence and articulation comparison, a three-terminal
block with one isolate can require a further payment only for a
single untested edge and a small actual completion.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3400000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W : Piece n}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem Triad.bridge_at (g : q.Triad J) (hx : x ∈ subtourLP n)
    (hm : (q.strings J).card = 1) (hu : U ∈ J) : unitVa x U ≤ q.bridgeCreditAt J := by
  rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨g.rel,g.single_count hm⟩)]
  exact single_le_sum (f:=unitVa x) (fun V hv => q.unitVa_nn_at hx
    (q.blocks.sub _ (mem_filter.mp g.rel.1).1 hv)) hu

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def bridgeException (J : Finset (Piece n)) :=
  (q.strings J).card = 1 ∧ q.marked J = ∅ ∧ P.failures J = 1 ∧
    B.completionCap J + qE*q.hardLoss J < 0.049

theorem bridge_double (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (g : q.Triad J) (hm : (q.strings J).card = 1)
    (hd : P.failures J = 2) (hc : B.completionCap J < 0.091) :
    P.remainingPrice A G J ≤ q.bridgeCreditAt J := by
  have hb := (mem_filter.mp g.rel.1).1
  obtain ⟨U,W,L⟩ := g.attach hm (B.basis J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  have hc' : B.completionCap J < 1 := by linarith only [hc]
  have hf : (∑ e ∈ B.heavy J \ q.trialEdges (q.portion P.tree J) J, (1-q.cap e)) ≤
      q.loss U + q.extra U + Column.f := by
    rcases L.pair_faces hx hq hd.ge (B:=B) rfl hc' with h|h
    · have hp : 0.091 ≤ (Column.f:ℝ) := by norm_num [Column.f]
      linarith only [h,hp,hc]
    exact h.1
  obtain ⟨V,hv,hδ⟩ := L.signed_faces hx hd.ge (B:=B) rfl hc'
  have h₁ := P.failed_pair_price A G hx hq hs hsat L hd.ge hf
  have h₂ := P.failed_pair_price A G hx hq hs hsat L hd.ge hδ
  have hn : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  exact (end_allocation hn (R.child_excess hx (q.final_sub (q.blocks.sub _ hb hv))) h₁ h₂).trans
    (g.bridge_at hx hm hv)

theorem triad_bridge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hf : A.funded S.book) (g : q.Triad J)
    (h : ¬ P.bridgeException J) :
    P.remainingPrice A G J ≤ q.bridgeCreditAt J := by
  by_cases he : P.singleException J
  · rcases he with ⟨hm,h₁,hh|⟨hd,hc,_⟩⟩
    · exact (h ⟨hm,h₁,hh⟩).elim
    have hn := mul_nonneg (add_nonneg zero_le_one qe_nonneg) (q.hard_nn hx J)
    exact P.bridge_double A G hx hq hs hsat g hm hd (by linarith only [hn,hc])
  have hp := P.triad_reduction A G hx hq hs hsat g he
  have hx' := P.xp_nn A G hx hq hf (mem_filter.mp g.rel.1).1
  rw [remainingPrice]
  linarith only [hp,hx',q.bridgeCreditAt_nn hx g.rel.1]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.triad_bridge
