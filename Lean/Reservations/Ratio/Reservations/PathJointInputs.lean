import Reservations.PathJointCost

/-!
# Section 6, the remaining comparisons after prices and opening kits

The variables of these hypotheses are the two actual families and
the directional assignment. Test totals, prescribed charges, rank,
chord and predecessor savings, fixed edges and tracked pairs are
computed from them. Only the remaining ledger fields are read.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {H : d.Region → Edges n}
  {chords : ∀ R, Labels (L.localPlan R).final.card} (P : PriceFamily L (L.quoted chords))
  (D : P.Directions) (A : PairRun L H)

structure Remaining (C : ChildTrees d) (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (M : Finset (Fin (C.fullPrescription K).count)) (W : Schedules.Realized L T)
    (r : Fin n) (g : Ledger) (u : TourTerms) : Prop where
  funded : P.admissible D
  pairs : A.Bound W
  attachments : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R
  triangle : (Column.zeta:ℝ)*((P.path D A.earlier).bill.unblocked -
      (P.path D A.earlier).bill.dPlus - g.edit) + (Column.B:ℝ)*u.bypass ≤
    u.score + P.bonus D A.earlier +
      (Column.v:ℝ)*Paths.Global.middle (((C.fullPrescription K).withMid M).links L hc ht)
  tokens : (Column.B:ℝ)*(P.path D A.earlier).bill.blocked ≤
    (Column.B:ℝ)*u.token + (Column.B:ℝ)*(Nsites L-A.count) +
    Bprime*(P.fixedCount - 2*Nsites L) + ((Column.B:ℝ)-Bprime)*L.sideContacts.total +
    (Column.B:ℝ)*u.bypass
  tour : TourAt c (P.jointCost A g u)
  localPrice : P.bases.rankCharge + (1+Paths.Global.T)*(P.path D A.earlier).bill.beyond +
    g.move + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      P.bases.exchangeGain + g.XP + L.childE + wi*(L.HO + 2*rootCharge hc d r)
  edits : τ*g.edit ≤ ordinaryPay L

variable {P D A} {C : ChildTrees d} {hc : IsMetric c} {ht : IsKruskal (-c) K}
  {M : Finset (Fin (C.fullPrescription K).count)} {W : Schedules.Realized L T}
  {r : Fin n} {g : Ledger} {u : TourTerms}

theorem Remaining.inputs (h : P.Remaining D A C hc ht M W r g u)
    (unit : lpCost c x = 1) (full : ∀ R, (L.localPlan R).Full) :
    (P.path D A.earlier).Inputs C hc ht M W r (P.affected g) (P.terms D A u) := by
  refine ⟨h.attachments,h.triangle,h.tokens,?_,h.localPrice,h.edits⟩
  obtain ⟨v,w,hw,hcost⟩ := h.tour
  exact ⟨v,w,hw,hcost.trans (P.joint_upper D A hc unit ht full h.funded W h.pairs g u)⟩

end Reservations.Grid.PriceFamily
#print axioms Reservations.Grid.PriceFamily.Remaining.inputs
