import Reservations.PathCoefficients

/-!
# Reducing the path field of the common-link bounds
The four geometric estimates below separate the covering tree, path
tour, local ranks, and terminal incidence. Child costs are computed on
the surviving children and jump costs are proved for actual contacts.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {tree K₀ : Labels n} {hc : IsMetric c} {r : Fin n}
  {a : Grid.Prices n} {links : CommonLinks L K₀} {W : Realized L tree}
  {credit : D.Region → Bands.Region.Step n → ℝ}

def raw (links : CommonLinks L K₀) :=
  (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*links.ledger.midLoss

def ordinaryPay (L : D.Schedules hx) :=
  (R:ℝ) * ∑ J, J.price * ∑ V ∈ (L.localPlan J).ordinary, Bands.Region.Schedule.allowance J V

def rootCharge (hc : IsMetric c) (D : Bands c x) (r : Fin n) :=
  chargeTotal hc D.u (roots c r) / 2

structure Ledger where
  W : ℝ
  U : ℝ
  Dplus : ℝ
  rank : ℝ
  XF : ℝ
  XP : ℝ
  move : ℝ
  affected : ℝ
  edit : ℝ
  marks : ℝ
  Va : ℝ

structure Estimates (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L tree)
    (r : Fin n) (a : Grid.Prices n) (credit : D.Region → Bands.Region.Step n → ℝ)
    (C : Contacts L) (g : Ledger) : Prop where
  tree : links.path ≤ 2*Nsites L+L.missing/2+g.W+(L.QO+L.QC)+g.U+L.HO-g.Dplus+g.rank-g.XF
  path : g.W ≤ raw links+bh*L.QO+T*(L.bridgeCredit+L.QO+L.QC+g.U+L.HO)+
    (T+bp)*(L.missing/2-L.bridgeCredit)+g.Dplus+g.move-g.XP+cs*g.affected+
    τ*g.edit+jumpRate*C.total+atSites L (rawSite W)
  localPrice : g.rank+(1+T)*g.U+g.move+(R:ℝ)*g.marks+cs*g.affected ≤
    (R:ℝ)*L.termRank+qE*L.QC+g.Va+L.extra+g.XF+g.XP+L.childE+
    wi*(L.HO+2*rootCharge hc D r)
  terminal : (R:ℝ)*(L.termRank+L.QC+L.counts r credit+(L.art-a.shared))+g.Va+
      (ordinaryPay L+(R:ℝ)*C.extra) ≤
    (R:ℝ)*(L.missing+missingMass c x D.u/2)+rq*L.QX+(R:ℝ)*g.marks+rh*L.HT
  edits : τ*g.edit ≤ ordinaryPay L
  children : Grid.bill hc D.u L.removals L.pathChildren ≤
    Grid.bill hc D.u L.removals a.pathChildren
  savings : a.pathSaving ≤ atSites L (improvement L)

variable {C : Contacts L} {g : Ledger}

theorem Estimates.bound (h : Estimates hc links W r a credit C g)
    (full : ∀ R, (L.localPlan R).Full) :
    links.path ≤
    (Collection.invV:ℝ)*(3/2-tourOpt c)+overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*links.ledger.midLoss
    + (d:ℝ)*L.missing - (R:ℝ)*L.counts r credit + (cQ:ℝ)*(L.QO+L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r)
    + atSites L (pathCharge W)-a.pathSaving + Grid.bill hc D.u L.removals a.pathChildren
    + (R:ℝ)*a.shared := by
  have hfees : τ*g.edit+jumpRate*C.total ≤
      (ordinaryPay L+(R:ℝ)*C.extra)+atSites L (jump L) := by
    linarith only [h.edits,C.charge full]
  have h' := Accounting.eliminate L.path_nonneg coefficients qE_eq d_eq rfl
    h.tree h.path h.localPrice h.terminal hfees
  rw [wi_eq] at h'
  unfold raw rootCharge at h'
  linarith only [h',L.child_budget hc full,h.children,h.savings,total_cost W]

theorem Estimates.complete (h : Estimates hc links W r a credit C g)
    (full : ∀ R, (L.localPlan R).Full) {tab : Retention.Table}
    (head : (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared + (cQ:ℝ)*(L.candidateFee) ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + Grid.bill hc D.u L.removals a.headChildren + a.headSites)
    (pay : (cQ:ℝ)*(L.tauBill) + a.headSites ≤ atSites L (allowance L) + (supply L r credit) +
    a.pathSaving + a.pairSaving + Grid.bill hc D.u L.removals a.spokeChildren) : Grid.Bounds hc links W r a credit tab :=
  ⟨h.bound full,head,pay⟩

end Reservations.Paths.Global
