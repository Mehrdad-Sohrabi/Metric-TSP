import CloudKeepSectionPlan
import CloudBlockCandidate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # From a completed trace to the actual path tour

The same purchased child trees determine the search basis, opening
tickets and directed tests.  Regions are processed by decreasing price,
then zero-cost edges are appended and the multiset is repaired.
-/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime Reservations.Paper.Basis
set_option maxHeartbeats 3500000
set_option maxRecDepth 14500
set_option quotPrecheck false

def sectionPrice (e : Sections.Entry) := e.1.2.1.1.1
def sectionJobs (e : Sections.Entry) := e.1.2.2

variable (last : Sections.Entry → Cable.Rows → Slip)

def pathPlan (p : SweepRoot × Layout) :=
  let q := p.1.1.1.1
  pathTour sectionPrice sectionJobs last
    (q,(Prim.cities (normalize q),prices q),sectionPlan p)

section
attribute [local irreducible] encList encPair encUnary encNat encRat pathTour sectionPlan normalize prices

theorem sectionPrice_time :
    ComputableInPolyTime sectionPrice Sections.entryEnc encRat :=
  (id' (encIn:=Sections.entryEnc)).fst'.snd'.fst'.fst'.fst'

theorem sectionJobs_time :
    ComputableInPolyTime sectionJobs Sections.entryEnc Pairs.ticketsCode :=
  (id' (encIn:=Sections.entryEnc)).fst'.snd'.snd'

theorem pathPlan_time
    (time : ComputableInPolyTime (fun p : Sections.Entry × Cable.Rows => last p.1 p.2)
      (encPair Sections.entryEnc Flex.linksCode) slipCode)
    (bound : Limited Sections.entryEnc last) :
    ComputableInPolyTime (pathPlan last) runEnc natEncoding := by
  unfold pathPlan
  have q := (fst sweepRootEnc layoutEnc).fst'.fst'.fst'
  have n := Prim.cities_poly.comp (normalize_poly.comp q)
  have tab := (n.prod (prices_poly.comp q)).prod sectionPlan_poly
  exact (pathTour_time sectionPrice sectionJobs last sectionPrice_time sectionJobs_time time bound).comp
    (q.prod tab)
end

noncomputable section
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Grid.PriceFamily
open Bands.Schedules Flex Flex.Measure Review
open scoped Classical
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {B : Grid.Blocks v.P} {C : ChildTrees d}
    {K : Finset (Label (n+1))}

local notation "data₀" => ((((input c,s),xs),n),b.1)

theorem pathPlan_spec (hn : 3 ≤ n+1) (hs : (s:ℝ) = d.u)
    (full : ∀ R, (v.P.localPlan R).Full)
    (optimal : ∀ R, Optimal (v.P.localPlan R) (B R))
    (hd : ReadsTree C (wirePlan data₀).1) (sub : ∀ R, (B R).lift ⊆ C.tree R)
    (ht : IsKruskal (-(realCost c)) K)
    (unit : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K, realCost c e)
    (bid : ∀ (P : PriceFamily v.P (v.P.quoted (paperChords v.P)))
      (A : P.Directions) (f : d.Region → Sections.Entry),
      P.admissible A → (∀ R, (A R).Saturated) → (∀ R, (A R).AllShares) →
      (∀ R, (A R).Parallel) → (∀ R, Sections.EntryFor P A R (f R)) → Bids last f P A) :
    ∃ htour : MetricTSP.IsTour (n+1) (pathPlan last data₀),
      cycleCost c htour < uniform ∨
      ∃ mid : Finset (Fin (C.fullPrescription K).count),
        Assembly.MiddleSeparates C v.P (K:=K) mid ∧
        (let links := ((C.fullPrescription K).withMid mid).links v.P (metric_gap hc) ht
         links.path - pathAt (metric_gap hc) links v.Q v.P.sideCredit uniform ≤
           -((Column.R:ℝ)*v.P.art) - atSites v.P (Paths.Global.improvement v.P)) := by
  obtain ⟨P,opt,_,A,fund,sat,allShares,par,I,f,nd,all,eq,info⟩ :=
    sectionPlan_spec hc hx v hs full optimal hd sub
  simp only [pathPlan,normalize_input,Prim.cities_correct,eq]
  exact pathTour_spec sectionPrice sectionJobs last v.Q P A hn hc (metric_gap hc)
    full (prices_correct hc) nd all (fun R => (info R).cluster.price) (fun R => (info R).packed)
    (bid P A f fund sat allShares par info) fund sat allShares par ht unit tight B opt C sub

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.pathPlan_time
#print axioms Reservations.Paper.Keep.Checked.pathPlan_spec
