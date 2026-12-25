import Reservations.SpokeAdvanceOrientFive
import Reservations.SpokeAdvancePaidSplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §12. Pay primary splits of both orientations with five matchings,
keeping the rest of the connector gain for later contacts. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
set_option maxHeartbeats 780000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {C : ChildTrees d} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {l w z : Fin L.m → ℝ}
  {far : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q z l w

def orientedSplit (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  farClass L i ∧ Orient.possible L i

theorem oriented_of_ready {i : Fin L.m} (ready : readySplit L i) : orientedSplit L i :=
  ⟨ready.1,.inl ready.2⟩

theorem paid_oriented (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L z) (hw : WitnessDirections L w)
    (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pay : Fin L.m → ℝ) (A : Finset (Fin L.m))
    (high : ∀ i ∈ A, 0.05 ≤ W.pairPrice i)
    (small : ∀ i ∈ A, W.balance i < L.price i * 0.00319)
    (bound : ∀ i, pay i + 18.55 * Early.funds L i ≤
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    (∑ i ∈ A, max 0 (pay i)) ≤ (∑ i ∈ A.filter (fun i => ¬orientedSplit L i), max 0 (pay i)) +
      12.55 * tourRoom W + 18.55 * (Early.Concentration.credit L - Early.credit L) := by
  refine (Orient.five_unpaid W hc hT full hn unit pay A).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  have keep : A \ Orient.allSites W pay = A.filter (fun i => i ∉ Orient.allSites W pay) := by
    ext i
    rw [mem_sdiff,mem_filter]
  rw [keep,sum_filter,sum_filter]
  refine sum_le_sum fun i hi => ?_
  by_cases paid : i ∈ Orient.allSites W pay
  · rw [ite_eq_right (not_not.mpr paid)]
    split <;> simp
  rw [ite_eq_left paid]
  rcases le_or_gt (pay i) 0 with no|pos
  · simp [max_eq_left no]
  have notReady : ¬orientedSplit L i := by
    intro ready
    apply paid
    have low := (bound i).trans (actual_far_price H E W hc hT ha full hq ht hw ready.1)
    exact mem_filter.mpr ⟨mem_univ _,pos,Mate.tight W hc hT ready.1 (high i hi) (small i hi) low,ready.2⟩
  rw [ite_eq_left notReady]

open Route in
theorem oriented_of_pair {i : Fin L.m} (hi : farClass L i)
    (full : (L.localPlan (L.site i)).Full) (split : Early.Split L i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (plain : Plain L i) (same : part L (top L i) X.A = part L (top L i) Y.A)
    (no : ¬ Third L i (Early.base L i) X.A Y.A) : orientedSplit L i := by
  have sep := anchors_separate X Y hi full split
  constructor
  · exact hi
  rcases two_pieces X Y hi full (Early.base_band L i) no with own|own
  · exact .inl ⟨_,plain,X,Y,rfl,same.symm,sep,own⟩
  exact .inr ⟨_,plain,X,Y,rfl,same.symm,sep,own⟩

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.paid_oriented


