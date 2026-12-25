import CloudBlockRouting
import CloudBlockRepair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Price the actual tour returned from the path script. Either it
attains the target directly, or the joint estimate may use a certified
middle set for precisely the tree that was bought. -/
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Pricing Bands
open Grid Grid.PriceFamily Schedules Paper.Cable Flex Pairs Paths.Global Review
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000
variable {α : Type} (price : α → ℚ) (jobs : α → List Pairs.Ticket) (last : α → Rows → Slip)

def pathTour (p : MatrixInput × (ℕ × List ℚ) × List α) :=
  Reservations.Price.run (p.1,dispatchList price jobs last p.2)

theorem pathTour_time {e : α ↪ List Bool}
    (hp : ComputableInPolyTime price e encRat)
    (hj : ComputableInPolyTime jobs e ticketsCode)
    (hl : ComputableInPolyTime (fun p : α × Rows => last p.1 p.2) (encPair e linksCode) slipCode)
    (hs : Limited e last) :
    ComputableInPolyTime (pathTour price jobs last)
      (encPair matrixEncoding (encPair valueCode (encList e))) natEncoding := by
  have pre := dispatchList_time price jobs last hp hj hl hs
  have b := snd matrixEncoding (encPair valueCode (encList e))
  exact Reservations.Price.run_poly.comp ((fst matrixEncoding _).prod (pre.comp b))

noncomputable section
variable {n : ℕ} {q : Prices (n+1)} {x : Vec (n+1)} {d : Bands (realCost q) x}
    {hx : x ∈ subtourLP (n+1)} {L : d.Schedules hx} {T K : Labels (n+1)} (W : Realized L T)
    (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions)
    {I : List d.Region} {f : d.Region → α}

theorem pathTour_spec (hn : 3 ≤ n+1) (hq : Metric q) (hc : IsMetric (realCost q))
    (full : ∀ R, (L.localPlan R).Full)
    {cs : List ℚ} (hcs : MetricTSP.edgeVec (n+1) cs = realCost q)
    (nd : I.Nodup) (all : I.toFinset = univ)
    (rate : ∀ R, (price (f R):ℝ) = R.price)
    (packed : ∀ R, Packed L R (jobs (f R)))
    (bid : Bids last f P A)
    (hf : P.admissible A) (hs : ∀ R, (A R).Saturated)
    (ha : ∀ R, (A R).AllShares) (hp : ∀ R, (A R).Parallel)
    (ht : IsKruskal (-(realCost q)) K) (unit : lpCost (realCost q) x = 1)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K, realCost q e)
    (B : Blocks L) (opt : P.bases.Achieves B)
    (C : ChildTrees d) (sub : ∀ R, (B R).lift ⊆ C.tree R) :
    ∃ htour : MetricTSP.IsTour (n+1) (pathTour price jobs last (input q,(n+1,cs),I.map f)),
      cycleCost q htour < uniform ∨
      ∃ mid : Finset (Fin (C.fullPrescription K).count),
        Assembly.MiddleSeparates C L (K:=K) mid ∧
        (let links := ((C.fullPrescription K).withMid mid).links L hc ht
         links.path - pathAt hc links W L.sideCredit uniform ≤
           -((Column.R:ℝ)*L.art) - atSites L (Paths.Global.improvement L)) := by
  obtain ⟨a,t,h,⟨receipt⟩⟩ := dispatchList_spec price jobs last W P A hc hcs
    nd all rate packed bid hf hs ha hp
  obtain ⟨htour,cost⟩ := path_printed hn hq hc a receipt
  refine ⟨htour,?_⟩
  rw [unit] at cost
  rcases lt_or_ge (cycleCost q htour) uniform with small|large
  · exact Or.inl small
  exact Or.inr (physical_path W B full hc hn ht unit tight opt h (large.trans cost) C sub)

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.pathTour_time
#print axioms Reservations.Paper.Basis.pathTour_spec
