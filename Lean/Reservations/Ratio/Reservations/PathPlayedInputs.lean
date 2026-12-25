import Reservations.PathPlayed

/-!
# Section 6, numerical comparisons still needed for the played tree

The only score hypothesis concerns the difference between actual
purchases and actual reservation charges. No tour-existence hypothesis
is needed. The assembled tree, realized pair credits, incidence and
tracking of stopped links are internal to the comparison.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card} {P : PriceFamily L (L.quoted chords)}
  (a : Played P W)

def terms (g : Ledger) (u : TourTerms) := P.terms a.dirs a.pairs (a.earned g u)

structure Charges (C : ChildTrees d) (hc : IsMetric c) (ht : IsKruskal (-c) K)
    (M : Finset (Fin (C.fullPrescription K).count))
    (r : Fin n) (g : Ledger) (u : TourTerms) : Prop where
  attachments : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R
  gain : (Column.zeta:ℝ)*(a.plan.bill.unblocked - a.plan.bill.dPlus - g.edit) +
    (Column.B:ℝ)*u.bypass ≤ a.score g u.token + P.bonus a.dirs a.pairs.earlier +
      (Column.v:ℝ)*Paths.Global.middle (((C.fullPrescription K).withMid M).links L hc ht)
  tokens : (Column.B:ℝ)*a.plan.bill.blocked ≤
    (Column.B:ℝ)*u.token + (Column.B:ℝ)*(Nsites L-a.pairs.count) +
    Bprime*(P.fixedCount - 2*Nsites L) + ((Column.B:ℝ)-Bprime)*L.sideContacts.total +
    (Column.B:ℝ)*u.bypass
  localPrice : P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
    g.move + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      P.bases.exchangeGain + g.XP + L.childE + wi*(L.HO + 2*rootCharge hc d r)
  edits : τ*g.edit ≤ ordinaryPay L

variable {a} {C : ChildTrees d} {hc : IsMetric c} {ht : IsKruskal (-c) K}
  {M : Finset (Fin (C.fullPrescription K).count)} {r : Fin n} {g : Ledger} {u : TourTerms}

theorem Charges.inputs (h : a.Charges C hc ht M r g u) (hn : 3 ≤ n)
    (unit : lpCost c x = 1) (full : ∀ R, (L.localPlan R).Full) :
    a.plan.Inputs C hc ht M W r (P.affected g) (a.terms g u) := by
  have h₁ : P.Remaining a.dirs a.pairs C hc ht M W r g (a.earned g u) :=
    ⟨a.funded,a.bound,h.attachments,h.gain,h.tokens,a.tour hn hc g u,h.localPrice,h.edits⟩
  exact h₁.inputs unit full

end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Charges.inputs
