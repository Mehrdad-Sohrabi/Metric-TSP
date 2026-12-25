import Reservations.PricedHead
import Reservations.OptimalOffers

/-!
# The payment target of the priced route

`PricedHead.Local` lets the head row use any exterior score `q` with its exterior ledger. This
file gives the assembly helpers of `Handoff.lean` and `OptimalOffers.lean` for it.

* `attachmentBillAt q` is `attachmentBill` with the debit `c_Q·candidateFee − extCost·q`;
  it equals `attachmentBill − extCost·(q − directScore)` (`attachmentBillAt_eq`).
* `assemble_local`, `assemble_local_optimal`: a priced local witness from the purchases,
  the score with its ledger, and one payment inequality (tree offers or optimal offers).
* `paid_at_iff`: at the optimal offers the payment inequality is the upper bound
  `tourOpt ≤ 3/2 − N_q/K` with `N_q = billCore − extCost·(q − directScore) − allowance(guaranteed)
  + 17.25·(totalScore − D₀)`.
* For the nonmixed score `q = plainScore`: `assemble_plain` (needs `NeededTest` for the ledger),
  and the sufficient form with the draft's nonmixed regional bill in place of the exterior debit
  (`paperBill`, `bill_plain_le_paper`, `paid_plain_of_paper`, `paper_iff`).
-/
noncomputable section
namespace Reservations.PricedHead
open Funded Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Directed
open Exterior.Exchange Exterior.Trees
set_option maxHeartbeats 2500000

section Bills
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}
    (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (tab : Retention.Table) (q : ℝ)

/-- `headBill` with the exterior score `q` in place of `directScore`. -/
def headBillAt (L : D.Schedules hx) (tab : Retention.Table) (q : ℝ) :=
    (gamma:ℝ)*(tab.average) + ((cQ:ℝ)*L.candidateFee - (extCost:ℝ)*q) -
    ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

/-- `attachmentBill` with the exterior score `q`. -/
def attachmentBillAt :=
  (cQ:ℝ)*L.tauBill + headBillAt hc L tab q - atSites L (allowance L) -
   supply L (Fin.last n) credit - pathRoom hc links W credit - childRoom hc L

theorem headBill_eq_at : headBill hc L tab = headBillAt hc L tab L.directScore := by
  unfold headBill headBillAt
  rw [L.debit_eq]

/-- Raising the exterior score lowers the bill by `extCost` per unit. -/
theorem attachmentBillAt_eq :
    attachmentBillAt hc links W credit tab q =
      attachmentBill hc links W credit tab - (extCost:ℝ)*(q - L.directScore) := by
  unfold attachmentBillAt attachmentBill headBillAt headBill
  rw [L.debit_eq]
  ring

def exactTotalsAt (amount : ℝ) : Direct.Totals :=
  ⟨0,headBillAt hc L tab q,pathRoom hc links W credit,amount⟩

/-- Charging the path and head rows at equality leaves the single priced bill. -/
theorem exact_rows_at {amount : ℝ} (paid : attachmentBillAt hc links W credit tab q ≤ amount) :
    Rows hc links W (exactTotalsAt hc links W credit tab q amount) credit tab q := by
  constructor
  · dsimp only [exactTotalsAt,summary,Effective.Summary.charges,pathRoom]
    exact le_of_eq (by ring)
  · dsimp only [exactTotalsAt,summary,Effective.Summary.charges,headBillAt]
    exact le_of_eq (by ring)
  · dsimp only [exactTotalsAt,summary,Effective.Summary.charges]
    unfold attachmentBillAt childRoom at paid
    linarith only [paid]

/-- **The tour bound for the priced route.** At the optimal offers the priced payment
inequality is an upper bound on the optimal tour. -/
theorem paid_at_iff (H D₀ : ℝ) :
    attachmentBillAt hc links W credit tab q ≤ allowanceTotal W (optimalOffers W hc H D₀) ↔
      tourOpt c ≤ 3/2 - (billCore hc links W credit tab - (extCost:ℝ)*(q - L.directScore) -
        allowanceTotal W (guaranteed W hc) + 17.25*(totalScore W hc H - D₀)) /
        (17.25 + (poleCost:ℝ) + Collection.invV) := by
  have hK := tour_rate_pos
  rw [attachmentBillAt_eq,bill_split,optimal_eq_guaranteed]
  constructor
  · intro h
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hK]
    linarith only [h]
  · intro h
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hK] at h
    linarith only [h]

/-- The nonmixed form of the bill: the exterior debit is replaced by the draft's nonmixed
regional bill with the root surcharge. -/
def paperBill :=
  attachmentBillAt hc links W credit tab 0 - (cQ:ℝ)*L.candidateFee +
    (cQ:ℝ)*(L.paperTotal + 2*Grid.chargeTotal hc D.u (Grid.roots c (Fin.last n)))

/-- With the nonmixed score the priced bill is at most the nonmixed form, with no hypothesis. -/
theorem bill_plain_le_paper :
    attachmentBillAt hc links W credit tab L.plainScore ≤ paperBill hc links W credit tab := by
  have h := L.plain_debit hc
  unfold paperBill attachmentBillAt headBillAt
  linarith only [h]

/-- The nonmixed form at the optimal offers, as an upper bound on the optimal tour. -/
theorem paper_iff (H D₀ : ℝ) :
    paperBill hc links W credit tab ≤ allowanceTotal W (optimalOffers W hc H D₀) ↔
      tourOpt c ≤ 3/2 - (paperBill hc links W credit tab +
        ((poleCost:ℝ) + Collection.invV)*(3/2 - tourOpt c) -
        allowanceTotal W (guaranteed W hc) + 17.25*(totalScore W hc H - D₀)) /
        (17.25 + (poleCost:ℝ) + Collection.invV) := by
  have hK := tour_rate_pos
  rw [optimal_eq_guaranteed]
  constructor
  · intro h
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hK]
    linarith only [h]
  · intro h
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hK] at h
    linarith only [h]

/-- `tourOpt` enters the nonmixed form only through `3/2 − tourOpt`, as in `bill_split`. -/
theorem paperBill_split :
    paperBill hc links W credit tab + ((poleCost:ℝ) + Collection.invV)*(3/2 - tourOpt c) =
      billCore hc links W credit tab - L.directDebit +
        (cQ:ℝ)*(L.paperTotal + 2*Grid.chargeTotal hc D.u (Grid.roots c (Fin.last n))) := by
  unfold paperBill attachmentBillAt headBillAt billCore headCore pathRoom pathCore
  ring

end Bills

section Assembly
variable {n : ℕ} {c x d' : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}

/-- **Priced assembly with tree offers** (`Directed.assemble_local` with any priced score). -/
theorem assemble_local (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (plans : TreeOffers x d') (hd : ∀ e, c e ≤ d' e)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (paid : let m := metricData hn hc hx unit ht
      attachmentBillAt hc (adj.links L hc ht) W credit tab q ≤
        allowanceTotal W (plans.offers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (Local hc ht W (m.H D.u) (m.D D.u)) := by
  intro m
  let a : Payments := ⟨0,headBillAt hc L tab q,pathRoom hc (adj.links L hc ht) W credit,
    plans.offers W hc (m.H D.u) (m.D D.u)⟩
  exact ⟨⟨tab,adj,a,credit,buy,plans.modified W hn hc unit ht hT hd,q,ext,
    exact_rows_at hc (adj.links L hc ht) W credit tab q paid⟩⟩

/-- **Priced assembly at the optimal offers** (`Directed.assemble_local_optimal` with any priced
score). -/
theorem assemble_local_optimal (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (paid : let m := metricData hn hc hx unit ht
      attachmentBillAt hc (adj.links L hc ht) W credit tab q ≤
        allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (Local hc ht W (m.H D.u) (m.D D.u)) := by
  intro m
  let a : Payments := ⟨0,headBillAt hc L tab q,pathRoom hc (adj.links L hc ht) W credit,
    optimalOffers W hc (m.H D.u) (m.D D.u)⟩
  exact ⟨⟨tab,adj,a,credit,buy,optimalOffers_modified W hn hc _ _,q,ext,
    exact_rows_at hc (adj.links L hc ht) W credit tab q paid⟩⟩

/-- **The nonmixed route.** Under the nonmixed dense test, a local witness follows from the
purchases and the payment inequality with the nonmixed score at the optimal offers. -/
theorem assemble_plain (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (W : Realized L T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (test : L.NeededTest ν)
    (paid : let m := metricData hn hc hx unit ht
      attachmentBillAt hc (adj.links L hc ht) W credit tab L.plainScore ≤
        allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (Local hc ht W (m.H D.u) (m.D D.u)) :=
  assemble_local_optimal hn hc unit ht W adj tab credit buy L.plainScore
    (L.plain_ext (by omega) hc unit ν hν test) paid

/-- The nonmixed route with the draft's nonmixed regional bill in the payment inequality. -/
theorem paid_plain_of_paper (hc : IsMetric c) (adj : Prescription D) (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (tab : Retention.Table) {amount : ℝ}
    (h : paperBill hc (adj.links L hc ht) W credit tab ≤ amount) :
    attachmentBillAt hc (adj.links L hc ht) W credit tab L.plainScore ≤ amount :=
  (bill_plain_le_paper hc (adj.links L hc ht) W credit tab).trans h

end Assembly
end Reservations.PricedHead
