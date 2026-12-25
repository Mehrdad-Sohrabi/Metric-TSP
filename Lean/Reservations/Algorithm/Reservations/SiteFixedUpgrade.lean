import Reservations.SiteStopHigh
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Upgrading a selected fixed label from the full-list margin (§12)

The estimate is for the actual cheapest label of the placed covering edge.
Up to 0.15 of the site's ordinary funds is used by each of the two
assignments, leaving the other 0.70 available to the later contacts.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {I : Type} {C : ChildTrees D} {P : ContactPlan L I}
  {T : Finset (Label (n+1))}
namespace ContactPlan.Placed
variable (E : P.Placed C)

theorem raw_le (j : I) :
    assignedPremium C (E.edge j) ≤ (Column.u:ℝ) + (1+(Column.u:ℝ)) *
      L.contactPremium (P.owner j) (P.source j) (P.target j) := by
  let i := P.owner j
  let A := E.paidAdj j
  have h : s(A.U,A.V) = s(P.source j,P.target j) := E.realized j
  have he : betweenEdges (P.source j) (P.target j) = A.labels := by
    rw [Adjacency.labels]
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h1,h2]
    rw [h1,h2,Bands.Region.swap_between]
  obtain ⟨e,hm,heq,_⟩ := contact_min (P.removed j) (P.remaining j) (P.adj j).2
  have hm' := (mem_inter.mp hm).1
  rw [he] at hm'
  have hp : 0 < L.price i := D.positive _
  have hb := div_le_div_of_nonneg_right (A.cheapest.2 e hm') hp.le
  change c A.least / L.price i - 1 ≤ _
  rw [contactPremium,heq,Bands.surcharge,mul_div_cancel₀ _ (by norm_num [Column.u])]
  linarith only [hb,le_max_right 0 (c e / L.price i - 1 - (Column.u:ℝ))]

theorem upgrade_price (j : I) (mass : 0.65 ≤ (L.site (P.owner j)).link (P.source j) (P.target j)) :
    (Sites.σ:ℝ) - 0.0001 - assignedCredit C L (E.edge j) ≤
      if 0.020 ≤ L.contactPremium (P.owner j) (P.source j) (P.target j)
      then 0.15*(0.073+2*0.35*0.03) else 0.45*L.contactPremium (P.owner j) (P.source j) (P.target j) := by
  have hs : (Sites.σ:ℝ) = (Column.b:ℝ)/Column.t*Column.rho := by
    exact_mod_cast (by decide +kernel : Sites.σ = Column.b/Column.t*Column.rho)
  have hc := E.fixed_floor j (by norm_num : (0.65:ℝ) ≤ 1) mass
  split
  · have hh := Grid.sc_le (by decide +kernel : Sites.σ ≤ 3/100)
    push_cast at hh
    linarith only [hh,hc]
  have ha : 0.65 ≤ min 1 (lowAllMass (C.adj (E.edge j).1 (E.edge j).2)) :=
    le_min (by norm_num) (mass.trans_eq (E.link_eq j).symm)
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) (assigned_range C (E.edge j)).1)
    path_b_nonneg
  have hu := E.raw_le j
  have hh : (Column.b:ℝ)/Column.t * (1-0.65) ≤ 0.20 := by
    norm_num [Column.b,Column.t,Column.rho,Column.p]
  have hn := mul_le_mul_of_nonneg_right hh (assigned_range C (E.edge j)).1
  rw [assignedCredit,hs]
  have pos : 0 ≤ L.contactPremium (P.owner j) (P.source j) (P.target j) := surcharge_nn _ _
  norm_num [Column.u] at hu
  linarith only [pos,hl,hu,hn]

theorem upgrade (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (j : I) (hp : L.Principal (P.owner j)) (hz : (L.trial (P.owner j)).z < (k0:ℝ))
    (mass : 0.65 ≤ (L.site (P.owner j)).link (P.source j) (P.target j)) :
    L.price (P.owner j) * ((Sites.σ:ℝ) - 0.0001 - assignedCredit C L (E.edge j)) ≤
      0.15 * localFunds W (P.owner j) := by
  have pos := sitePrice_nonneg L (P.owner j)
  by_cases h : W.pairPrice (P.owner j) < 0.020
  · have hh := cheap_pair_funds W hc hT (hz.trans_le Incidence.paperPolicy.ordered') h
    have hs := Grid.sc_le (by decide +kernel : Sites.σ ≤ 3/100)
    push_cast at hs
    have hl : (Sites.σ:ℝ) - 0.0001 - assignedCredit C L (E.edge j) ≤ 0.15*(0.073+2*0.35*0.03) := by
      linarith only [hs,E.fixed_floor j (by norm_num : (0.65:ℝ) ≤ 1) mass]
    linarith only [hh,mul_le_mul_of_nonneg_left hl pos]
  have hh := assignment_funds W hc hT hp (P.removed j) (P.remaining j) mass (le_of_not_gt h)
  have he := mul_le_mul_of_nonneg_left (E.upgrade_price j mass) pos
  split_ifs at hh he <;> linarith only [hh,he]
end ContactPlan.Placed
end Reservations.Assembly
