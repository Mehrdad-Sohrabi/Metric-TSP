import CloudJointOptions
import CloudJointSheetsTable
import CloudWallCap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Four candidate tours from a single physical table

Computing both spine classes keeps the candidate generator independent
of the payments used in the analytic estimate. Every admissible payment
vector is dominated by the common schedule cap. -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
open OldRows
set_option maxHeartbeats 1540000
set_option maxRecDepth 11700

abbrev Groups := List ℕ × List ℕ × List ℕ
abbrev Offer := MatrixInput × OldRows.Program
abbrev groupsCode := encPair nodeCode (encPair nodeCode nodeCode)
abbrev offerCode := encPair matrixEncoding programCode
abbrev offersCode := encPair offerCode groupsCode

def offers (x : Offer × Groups) : List (List ℕ) :=
  let c := x.1.1
  let a := x.1.2
  let m := arrange a x.2.1
  let g := arrange a x.2.2.1
  let s := arrange a x.2.2.2
  [Fresh.tour (c,m),bridgeTour (c,g),dyed true (c,s),dyed false (c,s)]

section
attribute [local irreducible] encList encPair encNat encRat encBits encUnary
attribute [local irreducible] arrange Fresh.tour bridgeTour dyed

theorem offers_poly : ComputableInPolyTime offers offersCode (encList natEncoding) := by
  have x := fst offerCode groupsCode
  have v := snd offerCode groupsCode
  have m := arrange_poly.comp (x.snd'.prod v.fst')
  have g := arrange_poly.comp (x.snd'.prod v.snd'.fst')
  have s := arrange_poly.comp (x.snd'.prod v.snd'.snd')
  have last := (cons natEncoding).comp (((dyed_poly false).comp (x.fst'.prod s)).prod (const []))
  have pair := (cons natEncoding).comp (((dyed_poly true).comp (x.fst'.prod s)).prod last)
  have tail' := (cons natEncoding).comp ((bridgeTour_poly.comp (x.fst'.prod g)).prod pair)
  exact (cons natEncoding).comp ((Fresh.tour_poly.comp (x.fst'.prod m)).prod tail')
end

noncomputable section
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff
open Manuscript.Sparse Manuscript.Sparse.Shore
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {pay : Fin L.m → ℝ} {q : Reservations.Prices (n+1)}
  {a : OldRows.Program} {r : Groups}

structure GroupsAt (W : Realized L T) (r : Groups) : Prop where
  marker : ∀ i : Fin L.m, i.val ∈ r.1 ↔ i ∈ nearSites L (capDue W)
  bridge : ∀ i : Fin L.m, i.val ∈ r.2.1 ↔ i ∈
    (regularSites L (capDue W)).filter (fun j => ¬Triangle.Stayed L j)
  spine : ∀ i : Fin L.m, i.val ∈ r.2.2 ↔ i ∈
    (regularSites L (capDue W)).filter (Triangle.Stayed L)

def QuotedBy (q : Reservations.Prices (n+1)) (out : List (List ℕ)) (cost : ℝ) :=
  ∃ l ∈ out, ∃ ht : MetricTSP.IsTour (n+1) l, cycleCost q ht ≤ cost

theorem quoted_by (ok : OldRows.Good W a) (groups : GroupsAt W r)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) (hq : Reservations.Metric q)
    (eq : realCost q = c) (P : Reservations.Manuscript.Sparse.Prices W pay) :
    QuotedBy q (offers ((input q,a),r)) (markerCost W pay) ∧
    QuotedBy q (offers ((input q,a),r)) (bridgeCost W pay) ∧
    QuotedBy q (offers ((input q,a),r)) (spineCost W pay) := by
  have cap := prices_capDue hc hT W
  have le := le_capDue P
  obtain ⟨ht,price⟩ := marker_from_near full hT hc hn unit hq eq cap (ok.recorded groups.marker)
  obtain ⟨hg,cost⟩ := bridge_from_regular full hT hc hn unit hq eq cap (ok.recorded groups.bridge)
  obtain ⟨b,hs,low⟩ := spine_from_regular full hT hc hn unit hq eq cap (ok.recorded groups.spine)
  refine ⟨⟨_,List.mem_cons_self ..,ht,price.trans (markerCost_antitone W le)⟩,
    ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),hg,cost.trans (bridgeCost_antitone W le)⟩,
    ⟨dyed b (input q,arrange a r.2.2),?_,hs,low.trans (spineCost_antitone W le)⟩⟩
  cases b <;> simp only [offers,List.mem_cons,true_or,or_true]

theorem QuotedBy.bound {out : List (List ℕ)} {cost y : ℝ} (h : QuotedBy q out cost)
    (floor : ∀ l ∈ out, ∀ ht : MetricTSP.IsTour (n+1) l, y ≤ cycleCost q ht) : y ≤ cost := by
  obtain ⟨l,mem,ht,price⟩ := h
  exact (floor l mem ht).trans price

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.offers_poly
#print axioms Reservations.Paper.Cable.quoted_by
