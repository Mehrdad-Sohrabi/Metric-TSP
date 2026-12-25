import CloudExteriorExposure
import CloudExteriorCountTime
import Reservations.CloudExteriorProposal

/-! Composition of the fit and branch selector with the two sample
objectives. Any implemented moment routine satisfying the two finite
identities yields a deterministic list of decisions. Each conclusion
uses a single outcome compatible with every decision. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 440000
set_option maxRecDepth 6500
attribute [local irreducible] iterations Trees.increment denominator updates encUnary encList encPair encRat encBits
variable {α : Type} {counter : Counter} {n : ℕ} {xs : List ℚ}

abbrev Moment (α : Type) := Score (α × List Pair)

def select (counter : Counter) (data : α → Input) (F : Moment α) (a : α) :=
  (run F (fun p => (queries (data p.1).1).length) (a,updates counter (data a))).reverse

theorem select_core_time {enc : α ↪ List Bool} {data : α → Input} {F : Moment α}
    {prepare : α → List Pair} (fitTime : ComputableInPolyTime prepare enc bookEnc)
    (read : ComputableInPolyTime data enc inputEnc)
    (score : ComputableInPolyTime F (encPair (encPair enc bookEnc) encBits) statsEncoding) :
    ComputableInPolyTime (fun a => (run F (fun p => (queries (data p.1).1).length)
      (a,prepare a)).reverse) enc encBits := by
  have hk : ComputableInPolyTime (fun p : α × List Pair => (queries (data p.1).1).length)
      (encPair enc bookEnc) encUnary := count_time.comp (read.comp (fst enc bookEnc)).fst'
  have start : ComputableInPolyTime (fun a => (a,prepare a)) enc (encPair enc bookEnc) :=
    id'.prod fitTime
  exact bitsReverse.comp ((run_poly score hk).comp start)

theorem select_time {enc : α ↪ List Bool} {data : α → Input} {F : Moment α}
    (time : ComputableInPolyTime counter counterEnc encIntBin)
    (read : ComputableInPolyTime data enc inputEnc)
    (score : ComputableInPolyTime F (encPair (encPair enc bookEnc) encBits) statsEncoding) :
    ComputableInPolyTime (select counter data F) enc encBits := by
  exact select_core_time ((updates_time time).comp read) read score

variable {data : α → Input} {F : Moment α} {a : α}
    (hn : 2 ≤ n) (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (read : data a = (n,xs))
    (spec : Counts counter)

def Measured (counter : Counter) (F : Moment α) (a : α) (xs : List ℚ)
    (f : Sample n → RootLabel n → RootLabel n → ℝ) : Prop :=
  let l := history (search counter n xs)
  Measures F (a,l.map code) (probability l xs) (fun o => f o.1 o.2.1 o.2.2)

include read in
theorem selected (f : Sample n → RootLabel n → RootLabel n → ℝ)
    (ok : Measured counter F a xs f) :
    ∃ o : Outcome n, select counter data F a = responses o ∧
      0 < probability (history (search counter n xs)) xs o ∧
      f o.1 o.2.1 o.2.2 ≤ splitMean hx (fitted hn (search counter n xs)) f := by
  unfold select
  rw [read,updates_eq]
  exact expose hn hx _ f
    (count := fun p : α × List Pair => (queries (data p.1).1).length)
    (p := (a, (history (search counter n xs)).map code)) (by simp [read]) ok

variable {c : Vec (n+1)} (hc : IsMetric c) (unit : lpCost c (edgeVec (n+1) xs) = 1)
include hn hc unit read spec

theorem single_alternative {d : Bands c (edgeVec (n+1) xs)} (H : d.Schedules hx)
    (ok : Measured counter F a xs H.singleExit) {z : ℝ} (paid : H.Priced z) :
    ∃ o : Outcome n, select counter data F a = responses o ∧
      (z + (Column.precision:ℝ)/2 ≤
        3/2-uniform+Column.precision+(Collection.extMultiplier:ℝ)*Grid.missingMass c (edgeVec (n+1) xs) d.u ∨
        H.singleExit o.1 o.2.1 o.2.2 < uniform ∧ TourAt c (H.singleExit o.1 o.2.1 o.2.2)) := by
  obtain ⟨o,bit,_,le⟩ := selected hn hx read H.singleExit ok
  exact ⟨o,bit,H.single_exit_choice hn hc unit (search_valid spec hn xs) paid le⟩

open Proposals RecursiveTSP.Pricing Exchange

theorem proposal_alternative {ι : Type*} {D : Finset ι} {P I C U V : ι → Shore (n+1)} {s : ι → ℝ}
    (plan : Proposals.Plan c (edgeVec (n+1) xs) (Fin.last n) D P U V I C s)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ)
    (ok : Measured counter F a xs (Proposals.value c (edgeVec (n+1) xs) D P I C U V s)) :
    let f := Proposals.value c (edgeVec (n+1) xs) D P I C U V s
    ∃ o : Outcome n, select counter data F a = responses o ∧
      ((∑ i ∈ D, s i * Proposals.expected hx μ (P i) (I i) (C i) (U i) (V i)) ≤
         3 * (3/2-uniform+(Column.precision:ℝ)) ∨
         f o.1 o.2.1 o.2.2 < uniform ∧ TourAt c (f o.1 o.2.1 o.2.2)) := by
  obtain ⟨o,bit,_,le⟩ := selected hn hx read _ ok
  exact ⟨o,bit,plan.proposal_choice hn hc hx unit μ entropy (search_valid spec hn xs μ) le⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.select_time
#print axioms Reservations.Exterior.Code.single_alternative
#print axioms Reservations.Exterior.Code.proposal_alternative
