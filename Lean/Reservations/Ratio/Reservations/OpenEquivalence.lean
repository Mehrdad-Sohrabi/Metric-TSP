import Reservations.PaperAssembly
import Reservations.RatioScope

/-!
# How strong is the remaining assumption?

With the separate signed projection hypothesis fixed, PaperFinalOpen
is logically equivalent to the all-size tour guarantee at the stronger
unrounded factor. One direction is Claude's assembly. For the converse,
a uniform tour estimate excludes the hard-case premise in PaperFinalOpen.
A second equivalence localizes the signed hypothesis to exactly the
choices made by each witness. Both equivalences audit the outstanding
assumptions without proving that they hold.
-/
noncomputable section
namespace Reservations.Review
open TSPGap RecursiveTSP Assembly

/-- Under the all-size estimate the hard case cannot occur. -/
theorem discharge (est : AllSizes) : PaperFinalOpen := by
  intro n large c x hc hx _rc _rx unit _K _ht _size _tight low
  have h := tourOpt_le hc (est (by omega) c x hc hx)
  rw [unit, mul_one] at h
  unfold uniform at h
  exfalso
  linarith only [low,h]

/-- The precise logical scope of the second hypothesis after the first one is fixed. -/
theorem final_iff (signed : PaperSignedOpen) : PaperFinalOpen ↔ AllSizes := by
  refine ⟨?_, discharge⟩
  intro h n hn c x hc hx
  exact ProjectionBound.round
    (LinkReduction.reduce (PricedHead.reduce (pricedNeeded_of_final signed h))) hn hc hx

/-- Conditional on the signed hypothesis, the final obligation is equivalent
to the unrounded integrality-ratio bound. -/
theorem final_iff_ratio (signed : PaperSignedOpen) :
    PaperFinalOpen ↔ integralityRatio Set.univ ≤ uniform :=
  (final_iff signed).trans ratio_iff.symm


section Local
open Finset Classical Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec (n+1)}

/-- Only the chosen trees, and only thresholds outside the table's finite set
of cuts, need the signed projection. -/
def LocalSigned (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)) {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)} (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
    (tab : Retention.Table) : Prop :=
  ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
    (paperDiagramAt hc C (make (ProjectionBound.band c x s hs) hx) ht hn2 z).ProjAt c

/-- One obligation at each hard case. Signed projection applies only to the
choice of trees and table that pays the bill. This is weaker as a proof
requirement than asking separately for a universal projection theorem. -/
def Scoped : Prop :=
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
          LocalSigned hc hx C ht (by omega) tab ∧
          PaperNeedOpen hc hx C ht (by omega) tab ∧
            PricedPaidOpen hc ht W C tab (m.H s) (m.D s)


theorem scoped_of_both (signed : PaperSignedOpen) (h : PaperFinalOpen) : Scoped := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    D L m full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,need,paid⟩ := h large c x hc hx rc rx unit K₀ ht size tight low ext s hs
    event good full test middle direct fee site T hT W score
  exact ⟨dense,C,tab,fun z hz _ => signed large c x hc hx s hs C K₀ ht z hz,need,paid⟩

/-- The restricted signed hypothesis is sufficient for the purchase argument. -/
theorem scoped_reduces (h : Scoped) : PricedHead.Needed := by
  intro n large c x hc hx rc rx unit K₀ ht size tight low ext g s hs event good
    full test middle direct fee site T hT W score
  obtain ⟨dense,C,tab,signed,need,paid⟩ := h large c x hc hx rc rx unit K₀ ht size tight low ext s
    hs event good full test middle direct fee site T hT W score
  have buy : BuyOpen hc (make (ProjectionBound.band c x s hs) hx) ht C tab := by
    intro z hz hcut
    exact paperFlows (Nat.succ_pos n) C (make (ProjectionBound.band c x s hs) hx) hc ht hz
      (by omega) ht (Fin.last n) (signed z hz hcut) (need z hz hcut)
  exact assemble_priced (by omega) hc unit ht W (C.fullPrescription K₀) tab
    (fun _ _ => 0) buy _ (exteriorOpen_of_test (by omega) hc unit dense) paid

theorem scoped_iff : Scoped ↔ AllSizes := by
  constructor
  · intro h n hn c x hc hx
    exact ProjectionBound.round
      (LinkReduction.reduce (PricedHead.reduce (scoped_reduces h))) hn hc hx
  · intro est n large c x hc hx _rc _rx unit _K _ht _size _tight low
    have h := tourOpt_le hc (est (by omega) c x hc hx)
    rw [unit, mul_one] at h
    unfold uniform at h
    exfalso
    linarith only [low,h]

/-- No global signed assumption is needed in this equivalence. Either
direction still needs its left or right premise to prove the other. -/
theorem scoped_iff_ratio : Scoped ↔ integralityRatio Set.univ ≤ uniform :=
  scoped_iff.trans ratio_iff.symm

end Local

end Reservations.Review

#print axioms Reservations.Review.discharge
#print axioms Reservations.Review.final_iff
#print axioms Reservations.Review.final_iff_ratio

#print axioms Reservations.Review.scoped_of_both
#print axioms Reservations.Review.scoped_reduces
#print axioms Reservations.Review.scoped_iff_ratio
