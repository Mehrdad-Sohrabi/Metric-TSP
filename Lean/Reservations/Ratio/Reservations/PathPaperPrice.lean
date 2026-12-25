import Reservations.PathIncidenceChildren
import Reservations.PathShared
import Reservations.LocalPricesPrefix

/-!
# Proposition 6.1, with a specified path tour cost

The remaining geometric comparisons are the covering-tree inequality,
the path tour with its triangle and token estimates, the local rank
and exchange bound of Lemma 6.5, and the edit bound. The incidence
lemma and the reduction to the common path charge require no further
hypotheses. The two ledgers use identical secondary credits.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {tree K₀ : Labels n} {hc : IsMetric c} {r : Fin n}
  {a : Grid.Prices n} {links : CommonLinks L K₀} {W : Realized L tree}
  {C : Contacts L} {g : Ledger} {credit : D.Region → Bands.Region.Step n → ℝ}


def rawAt (links : CommonLinks L K₀) (β : ℝ) :=
  (Collection.invV:ℝ)*(3/2-β) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*links.ledger.midLoss

theorem ideal_eq_at (links : CommonLinks L K₀) (β : ℝ) :
    (v:ℝ)*(rawAt links β + bh*L.QO) = ideal L K₀ - β + (v:ℝ)*middle links := by
  unfold rawAt ideal middle bh Grid.overRate Collection.invV
  push_cast
  have h' : 0 < (h:ℝ) := Search.threshold_pos
  have hv := v_pos
  field_simp
  ring

theorem TourWitness.boundAt {u : TourTerms} (hw : TourWitness links W C g u)
    {β : ℝ} (hh : β ≤ upper L K₀ W g u) :
    g.W ≤ rawAt links β+bh*L.QO+T*(L.bridgeCredit+L.QO+L.QC+g.U+L.HO)+
    (T+bp)*(L.missing/2-L.bridgeCredit)+g.Dplus+g.move-g.XP+cs*g.affected+
    τ*g.edit+jumpRate*C.total+atSites L (rawSite W) := by
  unfold upper at hh
  have h' := Accounting.shared (base := ideal L K₀-β)
    (CsQs := (Price.η:ℝ)*rho*g.affected) (Ip := g.move) (XP := g.XP)
    (Yb := L.missing/2-L.bridgeCredit) (db := L.bridgeCredit)
    (Q := L.QO+L.QC) (U := g.U) (HO := L.HO) hw.total B_eq v_eq
    hw.triangle hw.tokens (by linarith only [hh]) (payments_eq W)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := normalize
  apply le_of_mul_le_mul_left _ v_pos
  rw [mul_add]
  simp only [mul_add,mul_sub,← mul_assoc,h₁,h₂,h₃,h₄,h₅]
  have hi := ideal_eq_at links β
  simp only [mul_add,← mul_assoc] at hi
  linarith only [h',hi]

/-- Geometric inputs for the two trees. The marks and the articulation
draw in the local inequality are the actual ones from Lemma 6.2. -/
structure PaperComparisons (hc : IsMetric c) (links : CommonLinks L K₀)
    (W : Realized L tree) (r : Fin n) (g : Ledger) (u : TourTerms) : Prop where
  tree : links.path ≤ 2*Nsites L + L.missing/2 + g.W + (L.QO + L.QC) +
    g.U + L.HO - g.Dplus + g.rank - g.XF
  tour : TourWitness links W L.sideContacts g u
  localPrice : g.rank + (1+T)*g.U + g.move + (R:ℝ)*L.markSum + cs*g.affected ≤
    (R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra + g.XF + g.XP + L.childE +
      wi*(L.HO + 2*rootCharge hc D r)
  edits : τ*g.edit ≤ ordinaryPay L

variable {u : TourTerms}

/-- Proposition 6.1 at the tracked option for every site. -/
theorem PaperComparisons.bound (h : PaperComparisons hc links W r g u)
    (full : ∀ R, (L.localPlan R).Full) {β : ℝ} (hb : β ≤ upper L K₀ W g u) :
    links.path ≤ rawAt links β + (d:ℝ)*L.missing - (R:ℝ)*L.counts r L.sideCredit +
      (cQ:ℝ)*(L.QO + L.QX) + (R:ℝ)*missingMass c x D.u/2 +
      ((k:ℝ)+sig)*chargeTotal hc D.u (roots c r) + atSites L (pathCharge W) -
      atSites L (improvement L) + Grid.bill hc D.u L.removals L.pathChildren := by
  have fees : τ*g.edit + jumpRate*L.sideContacts.total ≤
      (ordinaryPay L + (R:ℝ)*L.sideContacts.extra) + atSites L (jump L) := by
    linarith only [h.edits,L.sideContacts.charge full]
  have h' := Accounting.eliminate L.path_nonneg coefficients qE_eq d_eq rfl
    h.tree (h.tour.boundAt hb) h.localPrice (L.paper_terminal hc full r) fees
  rw [wi_eq] at h'
  unfold rootCharge at h'
  unfold Bands.Schedules.sideCredit
  linarith only [h',L.child_budget hc full,total_cost W]

end Reservations.Paths.Global
namespace Reservations.Review
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid Paths.Global
set_option maxHeartbeats 3300000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {tree K₀ : Labels (n+1)} {hc : IsMetric c}
  {links : CommonLinks L K₀} {W : Realized L tree}
  {g : Ledger} {u : TourTerms}

/-- The precise transfer required in the manuscript payment at the
common secondary credit, for any upper bound no worse than the path tour. -/
theorem paper_path_transfer (h : PaperComparisons hc links W (Fin.last n) g u)
    (full : ∀ R, (L.localPlan R).Full) {β : ℝ} (hb : β ≤ upper L K₀ W g u) :
    links.path - pathAt hc links W L.sideCredit β ≤
      -((R:ℝ)*L.art) - atSites L (improvement L) := by
  have h' := h.bound full hb
  rw [L.paper_children hc] at h'
  unfold rawAt at h'
  unfold pathAt
  linarith only [h']

theorem paper_path_cost (h : PaperComparisons hc links W (Fin.last n) g u)
    (full : ∀ R, (L.localPlan R).Full) :
    ∃ β : ℝ, TourAt c β ∧
      links.path - pathAt hc links W L.sideCredit β ≤
        -((R:ℝ)*L.art) - atSites L (improvement L) :=
  ⟨upper L K₀ W g u, h.tour.tour, paper_path_transfer h full le_rfl⟩

end Reservations.Review
#print axioms Reservations.Review.paper_path_transfer
#print axioms Reservations.Review.paper_path_cost
