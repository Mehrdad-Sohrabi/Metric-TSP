import Reservations.PaperAssembly
import Reservations.PricedPayment
import Reservations.PathReduction

/-!
# Finer open obligations for the priced payment and the threshold need

`PaperAssembly.lean` reduces the draft bound to `PaperSignedOpen` and `PaperFinalOpen`.
This file splits the two per-instance obligations of `PaperFinalOpen` that are still
compound, so that each owner has a precise Lean target.

**The priced payment** `PricedPaidOpen` is, by `pricedPaidOpen_iff`, an upper bound on the
optimal tour. It follows from three rows with free transfers `σ` and `τ`
(`pricedPaid_of_rows`):

* `PathRowOpen σ` (§6, workers H and D): `links.path ≤ pathAllowance + σ`, where
  `pathAllowance` is the right side of `Grid.Bounds.path` at the bill's prices.
  `pathRow_of_estimates` derives it from the §6 estimates `Paths.Global.Estimates`, with
  `σ = pathTransfer a`;
* `HeadRowOpen τ` (manuscript §5, worker G; the table average, worker A): the priced head row
  `headBillAt … plainScore ≤ τ` (G's `headBill_plain_le` bounds it by the table average and
  two residuals);
* `PairRowOpen σ τ` (§§9–12): the remaining pair charges plus `σ + τ` are paid by the
  optimal offers. With three tours of costs `Bs`, `Bl`, `Bp` (split and later-contact trees,
  §12.5, worker C; spokes, §11, worker F) it follows from the arithmetic `PairToursOpen`,
  which weights their gains over the guaranteed offers by `13.51`, `1.04` and `2.70` as in
  `allowanceTotal` (`pairRow_of_tours`).

**The threshold need** `PaperNeedOpen` follows from a per-threshold loss budget, a
restoration budget and a table dominating their sum (`paperNeed_of_split`).

`FineOpen` collects the finer obligations per instance, and `draft_of_fine` gives the draft
bound from `PaperSignedOpen` and `FineOpen`.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

section Payment
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T K₀ : Finset (Label (n+1))}
    (hc : IsMetric c) (links : CommonLinks L K₀) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (tab : Retention.Table) (q : ℝ)

/-- The priced bill of `FinalAssembly.lean` is worker G's `attachmentBillAt`. -/
theorem pricedBill_eq_at :
    pricedBill hc links W credit tab q = PricedHead.attachmentBillAt hc links W credit tab q := by
  unfold pricedBill pricedHeadBill PricedHead.attachmentBillAt PricedHead.headBillAt
  ring

/-- **The priced payment as an upper bound on the optimal tour** (as `paidOpen_iff`):
`tourOpt ≤ 3/2 − N/K` with `K = 17.25 + poleCost + 1/v` and
`N = billCore − extCost·(plainScore − directScore) − allowanceTotal(guaranteed)
+ 17.25·(totalScore − D₀)`. -/
theorem pricedPaidOpen_iff {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c)
    {hx : x ∈ subtourLP (n+1)} {D : Bands c x} {L : D.Schedules hx}
    {K₀ T : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table) (H D₀ : ℝ) :
    PricedPaidOpen hc ht W C tab H D₀ ↔
      tourOpt c ≤ 3/2 - (billCore hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) tab -
        (extCost:ℝ)*(L.plainScore - L.directScore) - allowanceTotal W (guaranteed W hc) +
        17.25*(totalScore W hc H - D₀)) / (17.25 + (poleCost:ℝ) + Collection.invV) := by
  unfold PricedPaidOpen
  rw [pricedBill_eq_at]
  exact PricedHead.paid_at_iff hc _ W _ tab _ H D₀

/-- The path allowance of the bill: the right side of `Grid.Bounds.path` at the bill's prices
(`pathSaving = 0`, `pathChildren = Child.path`, `shared = 0`), root `Fin.last n`. -/
def pathAllowance :=
    (Collection.invV:ℝ)*(3/2-tourOpt c) + overRate*overprice c x D.u
    - (Collection.invV:ℝ)*mergeGap c x K₀ D.u + (b:ℝ)/t*(links.ledger.midLoss)
    + (d:ℝ)*(L.missing) - (R:ℝ)*(L.counts (Fin.last n) credit) + (cQ:ℝ)*(L.QO + L.QX)
    + (R:ℝ)*missingMass c x D.u/2 + ((k:ℝ)+sig)*chargeTotal hc D.u (roots c (Fin.last n))
    + atSites L (pathCharge W) + bill hc D.u L.removals (fun U => Child.path (Grid.excess x U))

theorem pathRoom_eq :
    pathRoom hc links W credit = pathAllowance hc links W credit - links.path := by
  unfold pathRoom pathAllowance
  ring

/-- The pair charges of the bill: the τ-bill, minus the allowances at sites, the secondary
supply and the spoke children. -/
def pairCharges (L : D.Schedules hx) (credit : D.Region → Bands.Region.Step (n+1) → ℝ) :=
  (cQ:ℝ)*L.tauBill - atSites L (allowance L) - supply L (Fin.last n) credit - childRoom hc L

/-- The priced bill is the pair charges plus the head row minus the path room. -/
theorem pricedBill_rows :
    pricedBill hc links W credit tab q =
      pairCharges hc L credit + PricedHead.headBillAt hc L tab q -
        (pathAllowance hc links W credit - links.path) := by
  rw [pricedBill_eq_at]
  unfold PricedHead.attachmentBillAt pairCharges
  rw [pathRoom_eq]
  ring

/-- **Open obligation (§6, the path row; workers H and D).** The path ledger of the links is
at most the path allowance plus a transfer `σ` to the pair row. -/
def PathRowOpen (σ : ℝ) : Prop :=
  links.path ≤ pathAllowance hc links W credit + σ

/-- **Open obligation (manuscript §5, the head row; worker G, with the table average from
worker A).** The priced head row with the score `q` is at most a transfer `τ` to the pair
row. For `q = plainScore`, worker G's `headBill_plain_le` (`HeadResidual.lean`) bounds the
left side by `γ·tab.average` plus the residuals `c_Q·∑ removedPhi + c_Q·∑ price·smallPart`
minus the joint and local head allowances. -/
def HeadRowOpen (L : D.Schedules hx) (q τ : ℝ) : Prop :=
  PricedHead.headBillAt hc L tab q ≤ τ

/-- **Open obligation (§§9–12, the pair row).** The pair charges and both transfers are paid
by the offers. -/
def PairRowOpen (L : D.Schedules hx) (W : Realized L T) (σ τ H D₀ : ℝ) : Prop :=
  pairCharges hc L credit + σ + τ ≤ allowanceTotal W (optimalOffers W hc H D₀)

/-- The three rows give the priced payment inequality. -/
theorem pricedPaid_of_rows {σ τ H D₀ : ℝ} (path : PathRowOpen hc links W credit σ)
    (head : HeadRowOpen hc tab L q τ) (pair : PairRowOpen hc credit L W σ τ H D₀) :
    pricedBill hc links W credit tab q ≤ allowanceTotal W (optimalOffers W hc H D₀) := by
  rw [pricedBill_rows]
  unfold PathRowOpen at path
  unfold HeadRowOpen at head
  unfold PairRowOpen at pair
  linarith only [path,head,pair]

/-- The transfer of the path row at the prices `a` of the §6 estimates. -/
def pathTransfer (L : D.Schedules hx) (a : Grid.Prices (n+1)) :=
  bill hc D.u L.removals a.pathChildren -
    bill hc D.u L.removals (fun U => Child.path (Grid.excess x U)) -
    a.pathSaving + (R:ℝ)*a.shared

/-- The §6 estimates give the path row, with the transfer `pathTransfer a`. -/
theorem pathRow_of_estimates {a : Grid.Prices (n+1)} {Ct : Paths.Global.Contacts L}
    {g : Paths.Global.Ledger}
    (h : Paths.Global.Estimates hc links W (Fin.last n) a credit Ct g)
    (full : ∀ R, (L.localPlan R).Full) :
    PathRowOpen hc links W credit (pathTransfer hc L a) := by
  have hb := h.bound full
  unfold PathRowOpen pathAllowance pathTransfer
  linarith only [hb]

/-- The gain of a tour of cost `B` over the guaranteed offers, per coordinate. -/
def tourGain (W : Realized L T) (H D₀ B : ℝ) : ℝ :=
  max 0 (3/2 + D₀ - B - totalScore W hc H)

theorem tourGain_le (W : Realized L T) (H D₀ : ℝ) {B : ℝ} (t : TourAt c B)
    (best : TourAt c (3/2 + D₀ - totalScore W hc H)) :
    tourGain hc W H D₀ B ≤ 3/2 + D₀ - tourOpt c - totalScore W hc H := by
  have h₁ := tourOpt_le hc t
  have h₂ := tourOpt_le hc best
  exact max_le (by linarith only [h₂]) (by linarith only [h₁])

/-- **Open obligation (§§9–12, the pair arithmetic).** With tours of costs `Bs` (split tree),
`Bl` (later-contact tree) and `Bp` (spokes), the pair charges and both transfers are paid by
the guaranteed offers plus the tour gains with the weights of `allowanceTotal`. -/
def PairToursOpen (L : D.Schedules hx) (W : Realized L T) (σ τ H D₀ Bs Bl Bp : ℝ) : Prop :=
  pairCharges hc L credit + σ + τ ≤
    allowanceTotal W (guaranteed W hc) + 13.51*tourGain hc W H D₀ Bs +
      1.04*tourGain hc W H D₀ Bl + 2.70*tourGain hc W H D₀ Bp

/-- Three tours and the pair arithmetic give the pair row. The optimal offers gain
`17.25·(3/2 + D₀ − tourOpt − totalScore)` over the guaranteed offers, at least each tour's
gain, and `13.51 + 1.04 + 2.70 = 17.25`. -/
theorem pairRow_of_tours {σ τ H D₀ Bs Bl Bp : ℝ} (ts : TourAt c Bs) (tl : TourAt c Bl)
    (tp : TourAt c Bp) (best : TourAt c (3/2 + D₀ - totalScore W hc H))
    (h : PairToursOpen hc credit L W σ τ H D₀ Bs Bl Bp) :
    PairRowOpen hc credit L W σ τ H D₀ := by
  have e := optimal_eq_guaranteed hc W H D₀
  have gs := tourGain_le hc W H D₀ ts best
  have gl := tourGain_le hc W H D₀ tl best
  have gp := tourGain_le hc W H D₀ tp best
  unfold PairToursOpen at h
  unfold PairRowOpen
  rw [e]
  linarith only [h,gs,gl,gp]

end Payment

section Need
variable {n : ℕ} {c x : Vec (n+1)}

/-- **Open obligation (§8, the loss; worker A).** At every regular rational threshold the
loss of the paper's pools is within a budget `lossBudget z`. Worker A's `paper_loss_le`
compares it, per direction, with any other head; the draft's budget is `J·(C_r + L)`. -/
def NeedLossOpen (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (tab : Retention.Table)
    (lossBudget : ℝ → ℝ) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (Column.J:ℝ) * (paperPoolAt hc C (make (ProjectionBound.band c x s hs) hx) ht z).loss
        ((C.fullPrescription K₀).links (make (ProjectionBound.band c x s hs) hx) hc ht).ledger.m ≤
      lossBudget z

/-- **Open obligation (§8, the restoration; workers A and E).** At every regular rational
threshold the restoration volume of the tail cells at their prices is within a budget
`restoreBudget z`; the draft's budget is `J·G_η`. -/
def NeedRestoreOpen (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) (restoreBudget : ℝ → ℝ) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (∑ U ∈ Purchase.Offer.PrimaryFlow.Program.tails
        (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht hn2 z),
      tailUnitPos (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht hn2 z)
        (paperPoolAt hc C (make (ProjectionBound.band c x s hs) hx) ht z) U *
        Purchase.Offer.PrimaryFlow.Program.volumeCap x (Fin.last n) z U) ≤ restoreBudget z

/-- **Open obligation (§8, the table; worker A).** The table dominates both budgets at every
regular rational threshold. Its average enters the head row (`HeadRowOpen`). -/
def NeedTableOpen (tab : Retention.Table) (lossBudget restoreBudget : ℝ → ℝ) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    lossBudget z + restoreBudget z ≤ (Column.J:ℝ) * tab.value z

/-- The three budgets give the threshold need with the paper's heads. -/
theorem paperNeed_of_split (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) {lossBudget restoreBudget : ℝ → ℝ}
    (loss : NeedLossOpen hc hx C ht tab lossBudget)
    (restore : NeedRestoreOpen hc hx C ht hn2 tab restoreBudget)
    (table : NeedTableOpen tab lossBudget restoreBudget) :
    PaperNeedOpen hc hx C ht hn2 tab := by
  intro z hz hcut
  have h₁ := loss z hz hcut
  have h₂ := restore z hz hcut
  have h₃ := table z hz hcut
  linarith only [h₁,h₂,h₃]

end Need

/-- **The fine-grained open obligations (per hard-case instance).** Besides `PaperSignedOpen`:
* `NeededTestOpen L` (manuscript §5; worker G);
* child trees `C` and a table `tab` with budgets `lossBudget`, `restoreBudget` such that
  `NeedLossOpen`, `NeedRestoreOpen`, `NeedTableOpen` (§8; workers A and E);
* transfers `σ`, `τ` with `PathRowOpen σ` (§6; workers H and D) and `HeadRowOpen τ`
  (worker G; the table average, worker A);
* tours of costs `Bs`, `Bl` (§12.5; worker C) and `Bp` (§11; worker F), and the pair
  arithmetic `PairToursOpen` (§§9–12). -/
def FineOpen : Prop :=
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
        NeededTestOpen L ∧
        ∃ (C : ChildTrees D) (tab : Retention.Table) (lossBudget restoreBudget : ℝ → ℝ)
          (σ τ Bs Bl Bp : ℝ),
          NeedLossOpen hc hx C ht tab lossBudget ∧
          NeedRestoreOpen hc hx C ht (by omega) tab restoreBudget ∧
          NeedTableOpen tab lossBudget restoreBudget ∧
          PathRowOpen hc ((C.fullPrescription K₀).links L hc ht) W (fun _ _ => 0) σ ∧
          HeadRowOpen hc tab L L.plainScore τ ∧
          TourAt c Bs ∧ TourAt c Bl ∧ TourAt c Bp ∧
          PairToursOpen hc (fun _ _ => 0) L W σ τ (m.H s) (m.D s) Bs Bl Bp

set_option maxHeartbeats 1000000 in
/-- The fine-grained obligations imply the official list. The best existing tour needed by
`pairRow_of_tours` is the positive-list tour (`by_score`). -/
theorem paperFinal_of_fine (h : FineOpen) : PaperFinalOpen := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,lb,rb,σ,τ,Bs,Bl,Bp,loss,restore,table,path,head,ts,tl,tp,pair⟩ :=
    h large c x hc hx rc rx unit K₀ ht size tight low ext s hs event good
      full test middle direct fee site T hT W score
  refine ⟨dense,C,tab,paperNeed_of_split hc hx C ht (by omega) tab loss restore table,?_⟩
  have best : TourAt c (3/2 + m.D s - totalScore W hc (m.H s)) :=
    by_score W (by omega) hc unit ht
  exact pricedPaid_of_rows hc _ W _ tab L.plainScore path head
    (pairRow_of_tours hc W _ ts tl tp best pair)

/-- **The draft bound modulo the fine-grained obligations.** -/
theorem draft_of_fine (signed : PaperSignedOpen) (h : FineOpen) {n : ℕ} {c x : Vec n}
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_final signed (paperFinal_of_fine h) hn hc hx

/-- **The integrality gap modulo the fine-grained obligations.** -/
theorem gap_of_fine (signed : PaperSignedOpen) (h : FineOpen) :
    integralityRatio Set.univ < advertised :=
  gap_of_final signed (paperFinal_of_fine h)

end Reservations.Assembly
