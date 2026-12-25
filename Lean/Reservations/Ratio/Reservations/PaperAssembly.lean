import Reservations.FinalAssembly
import Reservations.PaperHeads

/-!
# The final assembly with the paper's designated heads

`FinalAssembly.lean` reduces the draft bound to named open obligations using the pools
`fullPoolR`, whose designated heads are the ends of the cheapest label of each link. The
paper instead keeps, in each direction, the child of the owner inside the side that
carries the largest share of the direction's mass (`PaperHeads.lean`). Its pool loses at
most what any other child of the owner inside the side would lose (`paper_loss_le`), so
the threshold need below is the one that matches the paper's `C_r + L`.

The reduction has the same shape as in `FinalAssembly.lean`:

* `PaperSignedOpen` (§13): the signed projection on every purchased system of the
  threshold diagrams with the paper's heads;
* `PaperNeedOpen` (§8): the scalar inequality of `paperFlows` at every regular rational
  threshold, for one table `tab`;
* `PaidOpen` (§§9–12) with the same table, or, for the head row with the nonmixed
  exterior score, `ExteriorOpen` and `PricedPaidOpen`.

The links, the table, the root `Fin.last n` and the zero secondary credits are the same in
the purchases and in the payment, exactly as in `FinalAssembly.lean`. The Kruskal tree of
`Needed` serves both for the free zero-cost links and for the ledger.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Defs
variable {n : ℕ} {c x : Vec (n+1)}

/-- The threshold diagram at `z` with the paper's heads: the full prescription's diagram on
the paper's initial retention at `η = eta z`, rooted at `Fin.last n`. -/
abbrev paperDiagramAt (hc : IsMetric c) {hx : x ∈ subtourLP (n+1)} {D : Bands c x}
    (C : ChildTrees D) (L : D.Schedules hx) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1) (z : ℝ) :=
  diagramWith (Nat.succ_pos n) (Fin.last n) (fullLabels D C (T := K₀))
    (paperHeads_spec (Nat.succ_pos n) (keep := initKeep x (Fin.last n) (Retention.eta z))
      (htop := initKeep_top x (Fin.last n) _) (hsingle := initKeep_single x (Fin.last n) _)
      C L hc ht ht (Fin.last n)) hn2 ht hc

/-- The paper's surviving pools at `z`: best heads and root clearing. -/
abbrev paperPoolAt (hc : IsMetric c) {hx : x ∈ subtourLP (n+1)} {D : Bands c x}
    (C : ChildTrees D) (L : D.Schedules hx) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (z : ℝ) :=
  paperPool (Nat.succ_pos n) (keep := initKeep x (Fin.last n) (Retention.eta z))
    (htop := initKeep_top x (Fin.last n) _) (hsingle := initKeep_single x (Fin.last n) _)
    C L hc ht ht (Fin.last n)

/-- **Open obligation (§8, the retention table with the paper's heads; workers A and E,
`PaperHeads.lean`).** At every regular rational threshold `z`:
`J·loss + ∑_U tailUnitPos(U)·min(e(U)/2, (e(U)-η)₊/(2-η)) ≤ J·tab.value z`, the loss of the
paper's pools (at most the paper's `C_r + L`, `paper_loss_le`) plus the restoration volume
of every tail cell with a positive incoming pool at its tail price (the paper's `G_η`), on
the initial retention at `η = eta z`. This is the scalar inequality of `paperFlows`.
Sufficient, not necessary: the paper also uses special walls (rules (i)–(iii), worker E)
and the site pools `A + I` (worker A), which lower the need. -/
def PaperNeedOpen (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (Column.J:ℝ) * (paperPoolAt hc C (make (ProjectionBound.band c x s hs) hx) ht z).loss
        ((C.fullPrescription K₀).links (make (ProjectionBound.band c x s hs) hx) hc ht).ledger.m +
      (∑ U ∈ Purchase.Offer.PrimaryFlow.Program.tails
          (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht hn2 z),
        tailUnitPos (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht hn2 z)
          (paperPoolAt hc C (make (ProjectionBound.band c x s hs) hx) ht z) U *
          Purchase.Offer.PrimaryFlow.Program.volumeCap x (Fin.last n) z U) ≤
      (Column.J:ℝ) * tab.value z

end Defs

/-- **Open obligation (§13, the signed input; worker B on the paper's allocation route,
`ChildKeys.lean`, worker D on `OddFree`, `TripleOdd.lean`).** Every threshold diagram with
the paper's heads (initial retention at `η = eta z`, root `Fin.last n`) has the signed
projection on every purchased system. -/
def PaperSignedOpen : Prop :=
  ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1)) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (C : ChildTrees (ProjectionBound.band c x s hs)) (K₀ : Finset (Label (n+1)))
    (ht : IsKruskal (-c) K₀) (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
    (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht (by omega) z).ProjAt c

/-- The signed input with the paper's heads follows from `OddAt` on their diagrams (the
condition `OddFree` on every purchased system). See `OddFreeCounter.lean` for the unrestricted case. -/
theorem signedPaper_of_oddAt
    (h : ∀ {n : ℕ} (large : 9956 ≤ n) (c x : Vec (n+1)) (hc : IsMetric c)
      (hx : x ∈ subtourLP (n+1)) (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ))
      (C : ChildTrees (ProjectionBound.band c x s hs)) (K₀ : Finset (Label (n+1)))
      (ht : IsKruskal (-c) K₀) (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
      (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht (by omega) z).OddAt c) :
    PaperSignedOpen := by
  intro n large c x hc hx s hs C K₀ ht z hz
  exact Purchase.Offer.Diagram.OddAt.toProjAt _ (h large c x hc hx s hs C K₀ ht z hz)

/-- The purchases at every regular rational threshold from the signed input and the
threshold need with the paper's heads: `paperFlows`. -/
theorem buyOpen_of_paper (signed : PaperSignedOpen) {n : ℕ} (large : 9956 ≤ n)
    {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) {tab : Retention.Table}
    (hn2 : 2 ≤ n+1) (need : PaperNeedOpen hc hx C ht hn2 tab) :
    BuyOpen hc (make (ProjectionBound.band c x s hs) hx) ht C tab := by
  intro z hz hcut
  exact paperFlows (Nat.succ_pos n) C (make (ProjectionBound.band c x s hs) hx) hc ht hz hn2 ht
    (Fin.last n) (signed large c x hc hx s hs C K₀ ht z hz) (need z hz hcut)

/-- **Open obligation (§§7–12 with the paper's heads): one table for the purchases and the
payment.** For every hard-case instance of `Directed.Needed`, child trees `C` (they always
exist, `ChildTrees.exists_trees`) and a retention table `tab` with `PaperNeedOpen` and
`PaidOpen` for the same `tab`. -/
def PaperPurchasePaymentOpen : Prop :=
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
          PaperNeedOpen hc hx C ht (by omega) tab ∧ PaidOpen hc ht W C tab (m.H s) (m.D s)

/-- **The reduction with the paper's heads.** -/
theorem needed_of_paper (signed : PaperSignedOpen) (pp : PaperPurchasePaymentOpen) :
    Directed.Needed := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    full test middle direct fee site T hT W score
  obtain ⟨C,tab,need,paid⟩ := pp large c x hc hx rc rx unit K₀ ht size tight low ext s hs
    event good full test middle direct fee site T hT W score
  have buy := buyOpen_of_paper signed large hc hx C ht (by omega) need
  exact assemble_local_optimal (by omega) hc unit ht W (C.fullPrescription K₀) tab
    (fun _ _ => 0) buy paid

/-- **The draft bound modulo the open obligations with the paper's heads.** -/
theorem draft_of_paper (signed : PaperSignedOpen) (pp : PaperPurchasePaymentOpen) {n : ℕ}
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  Directed.draft (needed_of_paper signed pp) hn hc hx

/-- **The integrality gap modulo the open obligations with the paper's heads.** -/
theorem gap_of_paper (signed : PaperSignedOpen) (pp : PaperPurchasePaymentOpen) :
    integralityRatio Set.univ < advertised :=
  Directed.gap (needed_of_paper signed pp)

/-- **Open obligations of the priced route with the paper's heads (§§5–12), per
hard-case instance:** the exterior ledger of the nonmixed score (`ExteriorOpen`), and child
trees `C` with one table `tab` satisfying `PaperNeedOpen` and `PricedPaidOpen`. -/
def PaperPricedOpen : Prop :=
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
          PaperNeedOpen hc hx C ht (by omega) tab ∧
            PricedPaidOpen hc ht W C tab (m.H s) (m.D s)

/-- **The priced reduction with the paper's heads.** `PaperSignedOpen` and `PaperPricedOpen`
give `PricedHead.Needed`, hence the draft bound. -/
theorem pricedNeeded_of_paper (signed : PaperSignedOpen) (pp : PaperPricedOpen) :
    PricedHead.Needed := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    full test middle direct fee site T hT W score
  obtain ⟨ledger,C,tab,need,paid⟩ := pp large c x hc hx rc rx unit K₀ ht size tight low ext s
    hs event good full test middle direct fee site T hT W score
  have buy := buyOpen_of_paper signed large hc hx C ht (by omega) need
  exact assemble_priced (by omega) hc unit ht W (C.fullPrescription K₀) tab
    (fun _ _ => 0) buy _ ledger paid

/-- **The draft bound modulo the priced route's open obligations with the paper's heads.** -/
theorem draft_of_paper_priced (signed : PaperSignedOpen) (pp : PaperPricedOpen) {n : ℕ}
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  PricedHead.draft (pricedNeeded_of_paper signed pp) hn hc hx

/-- **The integrality gap modulo the priced route's open obligations with the paper's
heads.** -/
theorem gap_of_paper_priced (signed : PaperSignedOpen) (pp : PaperPricedOpen) :
    integralityRatio Set.univ < advertised :=
  PricedHead.gap (pricedNeeded_of_paper signed pp)

section Exterior
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **Open obligation (§5 of the manuscript, the dense singleton estimate; worker G,
`HeadExterior.lean`, `PricedHead.lean`, `ScheduledTariff.lean`).** Some max-entropy limit
distribution of spanning trees passes the nonmixed dense test (`NeededTest`) on every
eligible region with a positive award. Its scalar part is the matrix condition `ext:matrix`
(Draft lines 1296–1361). -/
def NeededTestOpen (L : D.Schedules hx) : Prop :=
  ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.NeededTest ν

/-- The dense test gives the exterior ledger of the nonmixed score (`plain_ext`). -/
theorem exteriorOpen_of_test (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx} (h : NeededTestOpen L) : ExteriorOpen L := by
  obtain ⟨ν,hν,test⟩ := h
  exact L.plain_ext hn hc unit ν hν test

end Exterior

/-- **The official list of open obligations (per hard-case instance).** The dense singleton
test (`NeededTestOpen`, §5 of the manuscript), and child trees `C` with one table `tab`
satisfying the threshold need with the paper's heads (`PaperNeedOpen`, §8) and the priced
payment (`PricedPaidOpen`, §§9–12). Together with `PaperSignedOpen` (§13) this gives the
draft bound (`draft_of_final`). -/
def PaperFinalOpen : Prop :=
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
        NeededTestOpen L ∧ ∃ (C : ChildTrees D) (tab : Retention.Table),
          PaperNeedOpen hc hx C ht (by omega) tab ∧
            PricedPaidOpen hc ht W C tab (m.H s) (m.D s)

/-- The official list implies the priced route's obligations. -/
theorem pricedOpen_of_final (h : PaperFinalOpen) : PaperPricedOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,rest⟩ := h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
    full test middle direct fee site T hT W score
  exact ⟨exteriorOpen_of_test (by omega) hc unit dense,rest⟩

/-- **The reduction to the official list.** -/
theorem pricedNeeded_of_final (signed : PaperSignedOpen) (h : PaperFinalOpen) :
    PricedHead.Needed :=
  pricedNeeded_of_paper signed (pricedOpen_of_final h)

/-- **The draft bound modulo the official list of open obligations:** a Hamiltonian cycle of
cost at most `advertised = 1.499899562692` times the LP cost, strictly below if the LP cost
is positive. -/
theorem draft_of_final (signed : PaperSignedOpen) (h : PaperFinalOpen) {n : ℕ}
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  PricedHead.draft (pricedNeeded_of_final signed h) hn hc hx

/-- **The integrality gap modulo the official list of open obligations.** -/
theorem gap_of_final (signed : PaperSignedOpen) (h : PaperFinalOpen) :
    integralityRatio Set.univ < advertised :=
  PricedHead.gap (pricedNeeded_of_final signed h)

end Reservations.Assembly
