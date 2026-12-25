import Reservations.SpokeAdvancePaidWeighted
import Reservations.SpokeAdvanceMarkerBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Every plain split whose two anchors share their top component.
No restriction on third contacts or top-component multiplicity is needed. -/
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


open Route Matching
def plainSplit (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  orientedSplit L i ∨ Nonempty (Marker.Trace L i 0.025)

theorem paid_plain (H : (𝒵).Selection) (E : H.plan.Placed C)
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
    (∑ i ∈ A, max 0 (pay i)) ≤ (∑ i ∈ A.filter (fun i => ¬plainSplit L i), max 0 (pay i)) +
      20.66 * tourRoom W + 18.55 * (Early.Concentration.credit L - Early.credit L) := by
  have early := paid_weighted H E W hc hT ha full hq ht hw hn unit pay A high small bound
  let U := A.filter fun i => ¬orientedSplit L i
  let S := U.filter fun i => Nonempty (Marker.Trace L i 0.025)
  have obs : ∀ i ∈ S, Marker.Trace L i 0.025 :=
    fun i hi => Classical.choice (mem_filter.mp hi).2
  have price : ∀ i ∈ S, Mate.Tight W pay i := by
    intro i hi
    have mem : i ∈ A := (mem_filter.mp (mem_filter.mp hi).1).1
    have far := (obs i hi).good
    have low := (bound i).trans (actual_far_price H E W hc hT ha full hq ht hw far)
    exact Mate.tight W hc hT far (high i mem) (small i mem) low
  have off : ∀ i ∈ S, ¬Orient.possible L i := fun i hi ready =>
    (mem_filter.mp (mem_filter.mp hi).1).2 ⟨(obs i hi).good,ready⟩
  have late := Marker.budget W hc hT full hn unit pay price obs off
  have eq := sum_filter_add_sum_filter_not U (fun i => Nonempty (Marker.Trace L i 0.025))
    (fun i => max 0 (pay i))
  have rest : U.filter (fun i => ¬Nonempty (Marker.Trace L i 0.025)) =
      A.filter (fun i => ¬plainSplit L i) := by
    ext i
    simp only [U,mem_filter,plainSplit,not_or,and_assoc]
  rw [rest] at eq
  dsimp only [S,U] at eq late
  linarith only [early,late,eq]

theorem plain_of_third {i : Fin L.m}
    (hi : farClass L i) (flat : Plain L i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (eq : part L (top L i) X.A = part L (top L i) Y.A)
    (apart : part L (splitAt L i 0.025) X.A ≠ part L (splitAt L i 0.025) Y.A)
    (third : Third L i (splitAt L i 0.025) X.A Y.A)
    (full : (L.localPlan (L.site i)).Full) : plainSplit L i := by
  have ready : Scene L i 0.025 (part L (top L i) X.A) := ⟨flat,X,Y,rfl,eq.symm,apart⟩
  obtain ⟨A,_,ex,_⟩ := (at_chamber (L:=L) (i:=i) (h:=0.025) ⟨_,ready⟩).pieces
  have same : X.A = A.A := (anchor_exists hi full (mem_insert_self ..)).unique
    ⟨X.final,X.heavy⟩ ⟨A.final,A.heavy⟩
  rw [← same] at ex
  obtain ⟨z,hz,a,b⟩ := third
  obtain ⟨p,hp⟩ := (final_cell (mem_filter.mp X.final).2).1.nonempty
  obtain ⟨q,hq⟩ := (final_cell (mem_filter.mp Y.final).2).1.nonempty
  exact .inr ⟨⟨by constructor <;> norm_num,flat,hi,X,Y,ex,eq.symm.trans ex,apart,
    p,q,hp,hq,z,hz,a,b⟩⟩


theorem plain_of_pair {i : Fin L.m}
    (hi : farClass L i) (flat : Plain L i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (eq : part L (top L i) X.A = part L (top L i) Y.A)
    (split : Early.Split L i) (full : (L.localPlan (L.site i)).Full) : plainSplit L i := by
  by_cases third : Third L i (Early.base L i) X.A Y.A
  · exact plain_of_third hi flat X Y eq (anchors_separate X Y hi full split) third full
  exact .inl (oriented_of_pair hi full split X Y flat eq third)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.paid_plain
#print axioms Reservations.Assembly.Discount.Cutoff.plain_of_pair
