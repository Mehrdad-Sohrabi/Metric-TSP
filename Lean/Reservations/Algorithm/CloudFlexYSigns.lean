import CloudFlexXPoint
import CloudFlexXFar
import CloudFlexYSpread
import CloudFlexYSide
import CloudFlexDispatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All seven binary activation decisions from a site summary -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 9400

def extraSign (g : Evaluation) (K : Cells) (b : Bool) :=
  vacantTest g K b || (!(dormantSign g K) && sideSign g K b)
def indicatorQ (b : Bool) : ℚ := if b then 1 else 0
def signPair (g : Evaluation) (K : Cells) (b : Bool) : EndRates :=
  (indicatorQ (ordinarySign g K (member g b)),indicatorQ (extraSign g K b))
def signList (P : List Location) (g : Evaluation) (K : Cells) : Fees :=
  ((signPair g K false,signPair g K true),indicatorQ (witnessSign P g K),
    indicatorQ (farSign g K),dormantSign g K)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
    {p t l a w : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
    {rx : RationalData x} {G : List Evaluation}
local notation "𝕢" => L.localPlan (L.site i)
local notation "𝒵" => fundedRequests L p q t l w
local notation "𝒜" => Cheap.plan L rx

theorem indicatorQ_pos (b : Bool) : 0 < indicatorQ b ↔ b = true := by
  cases b <;> simp [indicatorQ]

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem extraSign_iff (hk : reads (n+1) K = (𝕢).contributes)
    (r : FirstOwner L) (s : FirstSource L) (rx : RationalData x) (b : Bool) :
    extraSign g K b = true ↔ 0 < (Cheap.plan L rx).out i (Sign.corner L i b) := by
  simp only [extraSign,Bool.or_eq_true,Bool.and_eq_true,h.vacantTest_iff hk r rx,
    h.sideSign_iff hk r s rx,Bool.not_eq_true',← Bool.not_eq_true,
    h.dormantSign_iff hk r rx,Cheap.plan,fundedSupplement]
  by_cases hd : Cheap.support L i
  · simp [hd]
  simp only [hd,ite_false,not_false_eq_true,true_and]
  have left := (freeOutput_bounds L i (Sign.corner L i b)).1
  have right := side_output_nn L i (Sign.corner L i b)
  constructor
  · rintro (h|h)
    · exact add_pos_of_pos_of_nonneg h right
    exact add_pos_of_nonneg_of_pos left h
  exact fun p => or_iff_not_imp_left.mpr fun no => by linarith only [p,not_lt.mp no]

theorem signPair_spec (hk : reads (n+1) K = (𝕢).contributes)
    (r : FirstOwner L) (s : FirstSource L) (hp : MediumChoice L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (b : Bool) :
    (0 < (signPair g K b).1 ↔ 0 < withLargePool L p q t l i (Sign.corner L i b)) ∧
    (0 < (signPair g K b).2 ↔ 0 < (𝒜).out i (Sign.corner L i b)) := by
  have he : members (n+1) (member g b) ∈ (L.step i).ends := by
    rw [h.member_eq]
    exact Sign.corner_mem L i b
  simp only [signPair,indicatorQ_pos,h.extraSign_iff hk r s rx,
    h.ordinarySign_iff hk r hp hq ht hl he,h.member_eq,and_self]

theorem signList_spec (hk : reads (n+1) K = (𝕢).contributes) (hs : Summaries L G)
    (r : FirstOwner L) (s : FirstSource L) (hp : MediumChoice L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (ha : FarChoice L a) :
    let f := signList (locations G) g K
    (0 < f.1.1.1 ↔ 0 < (𝒵).pool i (L.U i)) ∧ (0 < f.1.2.1 ↔ 0 < (𝒵).pool i (L.V i)) ∧
    (0 < f.1.1.2 ↔ 0 < (𝒜).out i (L.U i)) ∧ (0 < f.1.2.2 ↔ 0 < (𝒜).out i (L.V i)) ∧
    (0 < f.2.1 ↔ 0 < w i) ∧ (0 < f.2.2.1 ↔ 0 < a i) ∧
    (f.2.2.2 = true ↔ Cheap.support L i) := by
  have u := h.signPair_spec hk r s hp hq ht hl false
  have v := h.signPair_spec hk r s hp hq ht hl true
  exact ⟨u.1,v.1,u.2,v.2,(indicatorQ_pos _).trans (h.witnessSign_iff hk hs hw),
    (indicatorQ_pos _).trans (h.farSign_iff hk ha),h.dormantSign_iff hk r rx⟩
end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.signList_spec

