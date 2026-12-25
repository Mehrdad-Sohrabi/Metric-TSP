import CloudBlockSort
import CloudBlockFree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compose the executable parts of the path strategy. The local
bid stage is a separate subroutine. -/
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Pricing Bands
open Grid Grid.PriceFamily Schedules Paper.Cable Flex Pairs
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4700000
set_option maxRecDepth 9800

variable {α : Type} (price : α → ℚ) (jobs : α → List Ticket) (last : α → Rows → Slip)

def dispatchList (p : (ℕ × List ℚ) × List α) : Slip :=
  let step := serve (fun t => printFirst (jobs t)) last
  (stream step (orderJobs price p.2)).join (freebies p.1,[])

section
attribute [local irreducible] encList encPair encRat
variable {e : α ↪ List Bool}

theorem dispatchList_time (hp : ComputableInPolyTime price e encRat)
    (hj : ComputableInPolyTime jobs e ticketsCode)
    (hl : ComputableInPolyTime (fun p : α × Rows => last p.1 p.2) (encPair e linksCode) slipCode)
    (hs : Limited e last) :
    ComputableInPolyTime (dispatchList price jobs last) (encPair valueCode (encList e)) slipCode := by
  have limit : Limited e (fun t => printFirst (jobs t)) := by
    obtain ⟨b,h,hb⟩ := printFirst_limited
    exact ⟨_,h.comp (g:=jobs) hj.polyBounded_length,fun t es => hb _ _⟩
  have start := printFirst_time.comp ((hj.comp (fst e linksCode)).prod (snd e linksCode))
  have work := stream_time (serve_time start hl) (limit.serve hs)
  have result := work.comp ((orderJobs_time price hp).comp (snd valueCode (encList e)))
  have free := freebies_time.comp (fst valueCode (encList e))
  exact join_time.comp (result.prod (free.prod (const [])))

end

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T : Labels (n+1)} (W : Realized L T)
    (P : PriceFamily L (L.quoted (paperChords L))) (A : P.Directions)
    {I : List d.Region} {f : d.Region → α}

theorem dispatchList_spec (hc : IsMetric c)
    {cs : List ℚ} (hcs : MetricTSP.edgeVec (n+1) cs = c)
    (nd : I.Nodup) (all : I.toFinset = univ)
    (rate : ∀ R, (price (f R):ℝ) = R.price)
    (packed : ∀ R, Packed L R (jobs (f R)))
    (bid : Bids last f P A)
    (hf : P.admissible A) (hs : ∀ R, (A R).Saturated)
    (ha : ∀ R, (A R).AllShares) (hp : ∀ R, (A R).Parallel) :
    let result := dispatchList price jobs last ((n+1,cs),I.map f)
    ∃ (a : Played P W) (t : a.Tracking), t.BidStrategy ∧
      Nonempty (Recorded (a.pairs.actualKit a.reply) result.1 result.2) := by
  obtain ⟨J,hJ,eJ,ord,eq⟩ := orderJobs_real price nd all rate
  have zero := freebies_spec n cs
  rw [hcs] at zero
  obtain ⟨a,t,h,r⟩ := delivered _ last f W P A (opens hc jobs packed)
    bid hf hs ha hp J hJ eJ ord zero
  unfold dispatchList
  simp only [eq]
  exact ⟨a,t,h,r.recorded⟩

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.dispatchList_spec
#print axioms Reservations.Paper.Basis.dispatchList_time
