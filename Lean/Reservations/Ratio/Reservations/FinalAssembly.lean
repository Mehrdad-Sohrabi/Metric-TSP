import Reservations.FullPrices
import Reservations.OptimalOffers
import Reservations.PricedHead
import Reservations.TripleOdd

/-!
# The final assembly: `Directed.Needed` from the named open obligations

This file states the strongest reduction the current constructions reach. The draft's
target, a tour of cost at most `1.499899562692` times the LP cost (`Directed.draft`,
`Directed.gap`), follows from two named open propositions:

* `SignedOpen` (§13): the signed projection on every purchased system of the threshold
  diagrams;
* `PurchasePaymentOpen` (§§7–12): for every hard-case instance, a choice of child trees
  and of one retention table `tab` such that
  - `NeedOpen` (§8): `tab` dominates the threshold need `initNeed` at every regular
    rational threshold, and
  - `PaidOpen` (§§9–12): the attachment bill computed with the same `tab` is at most the
    allowance of the optimal offers; by `paidOpen_iff` this is an explicit upper bound on
    `tourOpt`.

Everything else is proved: the threshold diagrams (`fullDiagram`), their pools
(`fullPool`), the restoration prices and the absence of supplementary columns under the
initial retention (`initialFlowsR`), and the local witness at the optimal offers
(`assemble_local_optimal`).

The data are used consistently: the same full prescription `C.fullPrescription K₀` (with
the Kruskal tree `K₀` of `Needed` both for the free links and for the ledger), the same
table `tab`, the root `Fin.last n` (the root of `attachmentBill`), and zero secondary
credits (the bill does not depend on them, `attachmentBill_credit`) in `buy` and `paid`.

Choices that make the open statements *sufficient rather than necessary* are flagged in
their docstrings: the initial retention (no special walls), the pools `fullPool`
(designated heads at the ends of the cheapest label, no site pools), and the Direct
exterior score in the head row. `PricedHead` gives a weaker target with the nonmixed score
(`pricedNeeded_of_open` below).
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Defs
variable {n : ℕ} {c x : Vec (n+1)}

/-- The threshold diagram at `z` used by the purchases: the full prescription's diagram on
the paper's initial retention at `η = eta z`, rooted at `Fin.last n` (the root of the
attachment bill). -/
abbrev thrDiagram (hc : IsMetric c) {D : Bands c x} (C : ChildTrees D)
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1) (z : ℝ) :=
  fullDiagram (Nat.succ_pos n) C hn2 ht hc (Fin.last n)
    (keep := initKeep x (Fin.last n) (Retention.eta z))
    (htop := initKeep_top x (Fin.last n) _) (hsingle := initKeep_single x (Fin.last n) _)

/-- The surviving pools at `z`, with the paper's root clearing (`fullPoolR`). -/
abbrev thrPool (hc : IsMetric c) {hx : x ∈ subtourLP (n+1)} {D : Bands c x} (C : ChildTrees D)
    (L : D.Schedules hx) {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (z : ℝ) :=
  fullPoolR (Nat.succ_pos n) C L hc ht
    (keep := initKeep x (Fin.last n) (Retention.eta z))
    (htop := initKeep_top x (Fin.last n) _) (hsingle := initKeep_single x (Fin.last n) _)
    ht (Fin.last n)

/-- **Open obligation (§8, the retention table; workers A and E, `FullPrices.lean`).**
At every regular rational threshold `z`, in price units times `J`:
`J·loss + ∑_U J·s⁺(U)·min(e(U)/2, (e(U)-η)₊/(2-η)) ≤ J·tab.value z`, the signed loss of
the root-cleared pools plus the restoration volume of every tail cell with a positive
incoming pool at its tail price (the paper's `L + G_η`), on the initial retention at
`η = eta z`. This is the scalar inequality of `initialFlowsR`. Sufficient, not necessary:
the paper's accounting also uses special walls (rules (i)–(iii), worker E), the
largest-share head choice and the site pools `A + I` (worker A), which lower the need;
the pools here put the designated heads at the ends of the cheapest label. -/
def NeedOpen (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (Column.J:ℝ) * (thrPool hc C (make (ProjectionBound.band c x s hs) hx) ht z).loss
        ((C.fullPrescription K₀).links (make (ProjectionBound.band c x s hs) hx) hc ht).ledger.m +
      (∑ U ∈ Purchase.Offer.PrimaryFlow.Program.tails (thrDiagram hc C ht hn2 z),
        tailUnitPos (thrDiagram hc C ht hn2 z)
          (thrPool hc C (make (ProjectionBound.band c x s hs) hx) ht z) U *
          Purchase.Offer.PrimaryFlow.Program.volumeCap x (Fin.last n) z U) ≤
      (Column.J:ℝ) * tab.value z

/-- The purchases at every regular rational threshold for the full prescription: exactly
the `buy` field of `Directed.Local` with `adj := C.fullPrescription K₀`. -/
def BuyOpen (hc : IsMetric c) {hx : x ∈ subtourLP (n+1)} {D : Bands c x}
    (L : D.Schedules hx) {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (C : ChildTrees D) (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    Purchase.Offer.Diagram.OnFlows ((C.fullPrescription K₀).links L hc ht) tab z

/-- **Open obligation (§§9–12, the payment; workers C and F for the tours, G for the head
row, H and D for the path row).** The attachment bill of the full prescription, with the
table `tab` and zero secondary credits, is at most the allowance of the optimal offers.
By `paidOpen_iff` this is exactly `tourOpt ≤ 3/2 - N/K` with
`K = 17.25 + poleCost + 1/v` and `N = billCore - allowanceTotal(guaranteed)
+ 17.25·(totalScore - D₀)`: an upper bound on the optimal tour, to be supplied by the
connector (§12.5) and spoke (§11) tours, with `billCore` bounded by the path (§6), head
and exterior (§5 of the manuscript) estimates. With the Direct exterior score the head row
needs `DirectCovers` (worker G); `PricedPaidOpen` is the nonmixed variant. -/
def PaidOpen (hc : IsMetric c) {hx : x ∈ subtourLP (n+1)} {D : Bands c x}
    {L : D.Schedules hx} {K₀ T : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (C : ChildTrees D) (tab : Retention.Table) (H D₀ : ℝ) : Prop :=
  attachmentBill hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) tab ≤
    allowanceTotal W (optimalOffers W hc H D₀)

end Defs

/-- **Open obligation (§13, the signed input; worker B on the paper's allocation route,
worker D on `OddFree`).** Every threshold diagram of the full prescription (initial
retention at `η = eta z`, root `Fin.last n`) has the signed projection on every purchased
system. Routes: `Diagram.OddAt.toProjAt` (`TripleOdd.lean`; see `signedOpen_of_oddAt` and
`OddFreeCounter.lean` for the failure of the unrestricted shortcut), or
`AllocationsAt.toProjAt` (the paper's keys 33 and 55, the three event classes and the
source estimates). -/
def SignedOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1)) (hc : IsMetric c), x ∈ subtourLP (n+1) →
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (C : ChildTrees (ProjectionBound.band c x s hs)) (K₀ : Finset (Label (n+1)))
    (ht : IsKruskal (-c) K₀) (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
    (fullDiagram (Nat.succ_pos n) C (by omega) ht hc (Fin.last n)
      (keep := initKeep x (Fin.last n) (Retention.eta z))
      (htop := initKeep_top x (Fin.last n) _)
      (hsingle := initKeep_single x (Fin.last n) _)).ProjAt c

/-- The purchases at every regular rational threshold follow from the signed input and the
threshold need: `initialFlowsR` on the threshold diagram of the full prescription. -/
theorem buyOpen_of_need (signed : SignedOpen) {n : ℕ} (large : 9956 ≤ n) {c x : Vec (n+1)}
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) {tab : Retention.Table} (hn2 : 2 ≤ n+1)
    (need : NeedOpen hc hx C ht hn2 tab) :
    BuyOpen hc (make (ProjectionBound.band c x s hs) hx) ht C tab := by
  intro z hz hcut
  exact initialFlowsR (Nat.succ_pos n) C _ hc ht hz hn2 ht (Fin.last n)
    (signed large c x hc hx s hs C K₀ ht z hz) (need z hz hcut)

/-- **Open obligation (§§7–12): one table for the purchases and the payment.** For every
hard-case instance of `Directed.Needed`, after all its hypotheses, there are child trees
`C` and a retention table `tab` with `NeedOpen` and `PaidOpen` for the same `tab`. The
table is the only coupling: the purchases need `tab.value z` large at every threshold,
the head row pays `γ·tab.average` (`Table.integral_le_average`). -/
def PurchasePaymentOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    9956 ≤ (K₀.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := make D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ R, (L.localPlan R).Full) →
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
        totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
        ∃ (C : ChildTrees D) (tab : Retention.Table),
          NeedOpen hc hx C ht (by omega) tab ∧ PaidOpen hc ht W C tab (m.H s) (m.D s)

/-- **The exact interface (weakest form).** For every hard-case instance, child trees `C`
and a table `tab` with the purchases at every regular rational threshold (`BuyOpen`) and
the payment (`PaidOpen`) for the same `tab`. Any other purchase construction (special
walls, largest-share heads, site pools) plugs in here. -/
def BuyPaymentOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    9956 ≤ (K₀.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := make D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ R, (L.localPlan R).Full) →
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
        totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
        ∃ (C : ChildTrees D) (tab : Retention.Table),
          BuyOpen hc L ht C tab ∧ PaidOpen hc ht W C tab (m.H s) (m.D s)

/-- The exact interface gives `Directed.Needed` (`assemble_local_optimal`). -/
theorem needed_of_buy (h : BuyPaymentOpen) : Directed.Needed := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    full test middle direct fee site T hT W score
  obtain ⟨C,tab,buy,paid⟩ := h large c x hc hx rc rx unit K₀ ht size tight low ext s hs
    event good full test middle direct fee site T hT W score
  exact assemble_local_optimal (by omega) hc unit ht W (C.fullPrescription K₀) tab
    (fun _ _ => 0) buy paid

/-- The named obligations imply the exact interface. -/
theorem buyPayment_of_open (signed : SignedOpen) (pp : PurchasePaymentOpen) :
    BuyPaymentOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨C,tab,need,paid⟩ := pp large c x hc hx rc rx unit K₀ ht size tight low ext s hs
    event good full test middle direct fee site T hT W score
  exact ⟨C,tab,buyOpen_of_need signed large hc hx C ht (by omega) need,paid⟩

/-- **The reduction.** The two open obligations give `Directed.Needed`. The purchases at
every regular rational threshold are `initialFlowsR` on the threshold diagram of the
full prescription; the local witness is `assemble_local_optimal` with the same links,
table, root and zero credits. -/
theorem needed_of_open (signed : SignedOpen) (pp : PurchasePaymentOpen) : Directed.Needed := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    full test middle direct fee site T hT W score
  obtain ⟨C,tab,need,paid⟩ := pp large c x hc hx rc rx unit K₀ ht size tight low ext s hs
    event good full test middle direct fee site T hT W score
  have buy := buyOpen_of_need signed large hc hx C ht (by omega) need
  exact assemble_local_optimal (by omega) hc unit ht W (C.fullPrescription K₀) tab
    (fun _ _ => 0) buy paid

/-- **The draft bound modulo the open obligations:** a Hamiltonian cycle of cost at most
`advertised = 1.499899562692` times the LP cost, strictly below if the LP cost is
positive. -/
theorem draft_of_open (signed : SignedOpen) (pp : PurchasePaymentOpen) {n : ℕ}
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  Directed.draft (needed_of_open signed pp) hn hc hx

/-- **The integrality gap modulo the open obligations.** -/
theorem gap_of_open (signed : SignedOpen) (pp : PurchasePaymentOpen) :
    integralityRatio Set.univ < advertised :=
  Directed.gap (needed_of_open signed pp)

/-- `PaidOpen` is an upper bound on the optimal tour (`paid_optimal_iff`). -/
theorem paidOpen_iff {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) {hx : x ∈ subtourLP (n+1)}
    {D : Bands c x} {L : D.Schedules hx} {K₀ T : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (W : Realized L T) (C : ChildTrees D) (tab : Retention.Table)
    (H D₀ : ℝ) :
    PaidOpen hc ht W C tab H D₀ ↔
      tourOpt c ≤ 3/2 - (billCore hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) tab -
        allowanceTotal W (guaranteed W hc) + 17.25*(totalScore W hc H - D₀)) /
        (17.25 + (poleCost:ℝ) + Collection.invV) :=
  paid_optimal_iff hc _ W _ tab H D₀

/-- The signed input follows from `OddAt` on the threshold diagrams (worker B's
conjecture `OddFree` on every purchased system). -/
theorem signedOpen_of_oddAt
    (h : ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1)) (hc : IsMetric c),
      x ∈ subtourLP (n+1) →
      ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
      (C : ChildTrees (ProjectionBound.band c x s hs)) (K₀ : Finset (Label (n+1)))
      (ht : IsKruskal (-c) K₀) (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
      (fullDiagram (Nat.succ_pos n) C (by omega) ht hc (Fin.last n)
        (keep := initKeep x (Fin.last n) (Retention.eta z))
        (htop := initKeep_top x (Fin.last n) _)
        (hsingle := initKeep_single x (Fin.last n) _)).OddAt c) :
    SignedOpen := by
  intro n large c x hc hx s hs C K₀ ht z hz
  exact Purchase.Offer.Diagram.OddAt.toProjAt _ (h large c x hc hx s hs C K₀ ht z hz)

/-! ## The priced variant: the nonmixed exterior score in the head row

`Directed.Local.comp` fixes the head row's exterior score to `directScore`, whose debit
the project bounds only through `cutPrice` (worker G, `HeadExterior.lean`). `PricedHead`
accepts any exterior score `q` with its ledger. With `q = plainScore` the head debit is at
most the draft's nonmixed bill (`plain_debit`, no hypothesis), and the ledger follows from
the nonmixed dense singleton test (`plain_ext`). The reduction below targets
`PricedHead.Needed`, which still gives the draft bound (`PricedHead.draft`,
`PricedHead.gap`) and is implied by `Directed.Needed` (`PricedHead.of_directed`). -/

section Priced
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {T K₀ : Finset (Label (n+1))}

/-- `headBill` with the exterior score `q` in place of the Direct score. -/
def pricedHeadBill (hc : IsMetric c) (L : D.Schedules hx) (tab : Retention.Table) (q : ℝ) :=
    (gamma:ℝ)*(tab.average) + ((cQ:ℝ)*L.candidateFee - (extCost:ℝ)*q) -
    ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c (Fin.last n)) +
      (poleCost:ℝ)*(3/2-tourOpt c+precision) +
      (Ggap:ℝ)*skippedExcess hc x D.u +
      bill hc D.u L.removals (fun U => Child.head (Child.coeff (Grid.excess x U)) (Grid.excess x U)))

/-- `attachmentBill` with the exterior score `q`. -/
def pricedBill (hc : IsMetric c) {L : D.Schedules hx} (links : CommonLinks L K₀)
    (W : Realized L T) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (tab : Retention.Table) (q : ℝ) :=
  (cQ:ℝ)*L.tauBill + pricedHeadBill hc L tab q - atSites L (allowance L) -
   supply L (Fin.last n) credit - pathRoom hc links W credit - childRoom hc L

/-- The priced rows at equality in the path and head rows: the analogue of `exact_rows`. -/
theorem priced_rows (hc : IsMetric c) {L : D.Schedules hx} (links : CommonLinks L K₀)
    (W : Realized L T) (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (tab : Retention.Table) (q : ℝ) {amount : ℝ}
    (paid : pricedBill hc links W credit tab q ≤ amount) :
    PricedHead.Rows hc links W ⟨0,pricedHeadBill hc L tab q,pathRoom hc links W credit,amount⟩
      credit tab q := by
  constructor
  · dsimp only [PricedHead.summary,Effective.Summary.charges,pathRoom]
    exact le_of_eq (by ring)
  · dsimp only [PricedHead.summary,Effective.Summary.charges,pricedHeadBill]
    exact le_of_eq (by ring)
  · dsimp only [PricedHead.summary,Effective.Summary.charges]
    unfold pricedBill childRoom at paid
    linarith only [paid]

/-- The priced local witness at the optimal offers: purchases, an exterior score with its
ledger, and the priced payment inequality. -/
theorem assemble_priced {L : D.Schedules hx} (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀) (W : Realized L T)
    (adj : Prescription D) (tab : Retention.Table)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (adj.links L hc ht) tab z)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (paid : let m := metricData hn hc hx unit ht
      pricedBill hc (adj.links L hc ht) W credit tab q ≤
        allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (PricedHead.Local hc ht W (m.H D.u) (m.D D.u)) := by
  intro m
  let a : Funded.Payments := ⟨0,pricedHeadBill hc L tab q,pathRoom hc (adj.links L hc ht) W credit,
    optimalOffers W hc (m.H D.u) (m.D D.u)⟩
  exact ⟨⟨tab,adj,a,credit,buy,optimalOffers_modified W hn hc _ _,q,ext,
    priced_rows hc (adj.links L hc ht) W credit tab q paid⟩⟩

/-- **Open obligation (exterior ledger of the nonmixed score; worker G,
`HeadExterior.lean`, `PricedHead.lean`).**
`plainScore ≤ 3/2 - tourOpt + precision + extMultiplier·missingMass`. Route:
`Bands.Schedules.plain_ext` from the nonmixed dense singleton test `NeededTest` (open; its
scalar part is the matrix condition `ext:matrix`, Draft lines 1296–1361). -/
def ExteriorOpen (L : D.Schedules hx) : Prop :=
  L.plainScore ≤ 3/2-tourOpt c+(Column.precision:ℝ)+
    (Collection.extMultiplier:ℝ)*Grid.missingMass c x D.u

/-- **Open obligation (§§9–12 with the nonmixed head row; workers C, F, G, H, D).** As
`PaidOpen`, with the head debit `c_Q·candidateFee − extCost·plainScore`, which is at most
the draft's nonmixed regional bill (`plain_debit`). -/
def PricedPaidOpen (hc : IsMetric c) {L : D.Schedules hx} (ht : IsKruskal (-c) K₀)
    (W : Realized L T) (C : ChildTrees D) (tab : Retention.Table) (H D₀ : ℝ) : Prop :=
  pricedBill hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) tab L.plainScore ≤
    allowanceTotal W (optimalOffers W hc H D₀)

end Priced

/-- **Open obligations of the priced route (§§5–12), per hard-case instance:** the
exterior ledger of the nonmixed score, and child trees `C` with one table `tab` satisfying
`NeedOpen` and `PricedPaidOpen`. -/
def PricedOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    9956 ≤ (K₀.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    3/2-tourOpt c < (Column.margin:ℝ) → Regional.NoLargeFamily (n+1) c x (3/2-tourOpt c) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := make D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ R, (L.localPlan R).Full) →
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, Bands.Greedy L.priorityKey T → ∀ W : Realized L T,
        totalScore W hc (m.H s) ≤ 3/2-tourOpt c + m.D s →
        ExteriorOpen L ∧ ∃ (C : ChildTrees D) (tab : Retention.Table),
          NeedOpen hc hx C ht (by omega) tab ∧ PricedPaidOpen hc ht W C tab (m.H s) (m.D s)

/-- **The priced reduction.** `SignedOpen` and `PricedOpen` give `PricedHead.Needed`. -/
theorem pricedNeeded_of_open (signed : SignedOpen) (pp : PricedOpen) : PricedHead.Needed := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    full test middle direct fee site T hT W score
  obtain ⟨ledger,C,tab,need,paid⟩ := pp large c x hc hx rc rx unit K₀ ht size tight low ext s
    hs event good full test middle direct fee site T hT W score
  have buy := buyOpen_of_need signed large hc hx C ht (by omega) need
  exact assemble_priced (by omega) hc unit ht W (C.fullPrescription K₀) tab
    (fun _ _ => 0) buy _ ledger paid

/-- **The draft bound modulo the priced route's open obligations.** -/
theorem draft_of_priced (signed : SignedOpen) (pp : PricedOpen) {n : ℕ} {c x : Vec n}
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  PricedHead.draft (pricedNeeded_of_open signed pp) hn hc hx

/-- **The integrality gap modulo the priced route's open obligations.** -/
theorem gap_of_priced (signed : SignedOpen) (pp : PricedOpen) :
    integralityRatio Set.univ < advertised :=
  PricedHead.gap (pricedNeeded_of_open signed pp)

/-- The Directed route's obligations imply the priced route's: `Directed.Needed` implies
`PricedHead.Needed`, so the priced route is never harder. -/
theorem priced_weaker (signed : SignedOpen) (pp : PurchasePaymentOpen) : PricedHead.Needed :=
  PricedHead.of_directed (needed_of_open signed pp)

end Reservations.Assembly
