import CloudKeepPathPlan
import PaperContest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Connecting the §6 path tour to the common computed batch

The sweep uses the last city, even when the preliminary agenda in the
batch was generated with root zero.  The forest history, normalized
metric, shift and LP point all come from that same batch.
-/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime Reservations.Paper.Basis
set_option maxHeartbeats 3600000
set_option maxRecDepth 15000
set_option quotPrecheck false

def programData (p : Paper.Batch) : SweepRoot × Layout :=
  let result := p.2.1.1
  let c := result.1.2.2.1
  let s := result.1.2.2.2.2
  ((((c,s),p.1.2),p.1.1.1 - 1),result.2.1)

variable (last : Sections.Entry → Cable.Rows → Slip)

def pathOnly : More := fun p => [pathPlan last (programData p)]

section
attribute [local irreducible] encList encPair encUnary encNat encRat pathPlan

theorem programData_time :
    ComputableInPolyTime programData batchEncoding runEnc := by
  unfold programData
  have p := id' (encIn:=batchEncoding)
  have result := p.snd'.fst'.fst'
  have out := result.fst'.snd'.snd'
  have data := (out.fst'.prod out.snd'.snd').prod p.fst'.snd'
  exact (data.prod (binary_sub' p.fst'.fst'.fst' (const 1))).prod result.snd'.fst'

attribute [local irreducible] programData

theorem pathOnly_time
    (time : ComputableInPolyTime (fun p : Sections.Entry × Cable.Rows => last p.1 p.2)
      (encPair Sections.entryEnc Flex.linksCode) slipCode)
    (bound : Limited Sections.entryEnc last) :
    ComputableInPolyTime (pathOnly last) batchEncoding toursEncoding := by
  unfold pathOnly
  have t := (pathPlan_time last time bound).comp programData_time
  exact (ComputableInPolyTime.cons natEncoding).comp (t.prod (const []))
end

noncomputable section
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Grid.PriceFamily
open Bands.Schedules Flex Flex.Measure Review
open scoped Classical

theorem programData_batch {n : ℕ} (d : Prices (n+1)) (a : List ℚ) :
    let result := constructForest (input d,a)
    programData (batch (input d,a)) = ((((result.1.2.2.1,result.1.2.2.2.2),a),n),result.2.1) :=
  rfl

attribute [local irreducible] programData batch constructForest pathPlan
variable {n : ℕ} {d c : Prices (n+1)} {a : List ℚ} {s : ℚ}
    {D : Bands (realCost c) (edgeVec (n+1) a)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) a))
    {b : ShiftMachine.Bundle} (v : Built D hx b)
    {B : Grid.Blocks v.P} {C : ChildTrees D}
    {K : Finset (Label (n+1))}

local notation "data₀" => ((((input c,s),a),n),b.1)
local notation "result₀" => constructForest (input d,a)

theorem pathOnly_spec (hn : 3 ≤ n+1) (hs : (s:ℝ) = D.u)
    (norm : (result₀).1.2.2.1 = input c)
    (shift : (result₀).1.2.2.2.2 = s)
    (history : (result₀).2.1 = b.1)
    (full : ∀ R, (v.P.localPlan R).Full)
    (optimal : ∀ R, Optimal (v.P.localPlan R) (B R))
    (hd : ReadsTree C (wirePlan data₀).1) (sub : ∀ R, (B R).lift ⊆ C.tree R)
    (ht : IsKruskal (-(realCost c)) K)
    (unit : TSPGap.lpCost (realCost c) (edgeVec (n+1) a) = 1)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K, realCost c e)
    (bid : ∀ (P : PriceFamily v.P (v.P.quoted (paperChords v.P)))
      (A : P.Directions) (f : D.Region → Sections.Entry),
      P.admissible A → (∀ R, (A R).Saturated) → (∀ R, (A R).AllShares) →
      (∀ R, (A R).Parallel) → (∀ R, Sections.EntryFor P A R (f R)) → Bids last f P A)
    (floor : ∀ t ∈ pathOnly last (batch (input d,a)), ∀ htour : MetricTSP.IsTour (n+1) t,
      uniform ≤ cycleCost c htour) :
    ∃ mid : Finset (Fin (C.fullPrescription K).count),
      Assembly.MiddleSeparates C v.P (K:=K) mid ∧
      (let links := ((C.fullPrescription K).withMid mid).links v.P (metric_gap hc) ht
       links.path - pathAt (metric_gap hc) links v.Q v.P.sideCredit uniform ≤
         -((Column.R:ℝ)*v.P.art) - atSites v.P (Paths.Global.improvement v.P)) := by
  have mem : pathPlan last data₀ ∈ pathOnly last (batch (input d,a)) := by
    rw [pathOnly,programData_batch,norm,shift,history]
    exact List.mem_cons_self ..
  obtain ⟨htour,answer⟩ := pathPlan_spec last hc hx v hn hs full optimal hd sub ht unit tight bid
  exact answer.resolve_left (not_lt.mpr (floor _ mem htour))

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.programData_time
#print axioms Reservations.Paper.Keep.Checked.pathOnly_time
#print axioms Reservations.Paper.Keep.Checked.pathOnly_spec
