import Reservations.CloudGatedRefund
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single global estimate using every direction never exposed at a discarded wall. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls.Pruned
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "rows" => HeadTripod.Rows C

local notation "sch" => switchRow hn C L hc ht (T:=T) (root) z


local notation "nextFee" => terminalPremium (T:=T) hn C L hc ht enable pick z

local notation "changeCost" => switchTotal hn C L hc ht (T:=T) (root)
local notation "changeMean" => switchMean hn C L hc ht (T:=T) (root)

local notation "flatFee" => fixedBase (T:=T) hn C L hc ht enable pick

variable (en stop : Piece (n+1) → Prop)
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z
local notation "globalGain" => terminalGain hn C L hc ht (T:=T) (root) en stop (rule) (fees)

local notation "more" => paidExtra (T:=T) hn C L hc ht en

def instantAll := ∑ r : rows, instantRow (T:=T) hn C L hc ht r enable pick z
local notation "now" => instantAll (T:=T) hn C L hc ht enable pick
local notation "reserve" => reserveAll (T:=T) hn C L hc ht enable pick
local notation "track" => trailAll (T:=T) hn C L hc ht enable pick en

theorem recovered_grouped (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    reserve + now z + track frequency - more ≤ globalGain z + flatFee z + changeCost z + track (binary z) := by
  have cap : (∑ r : rows, sch r.1 r.2) = changeCost z := by
    rw [Fintype.sum_prod_type]
    rfl
  have grouped : reserve + now z + track frequency + (∑ r, nextFee r) ≤
      (∑ r, gain r) + changeCost z + more + track (binary z) := by
    rw [← cap]
    unfold reserveAll instantAll trailAll paidExtra
    simp only [← sum_add_distrib]
    exact sum_le_sum fun r _ => recovered_balance (T:=T) hn C L hc ht r enable pick z en stop hz
  have paid : fees (K) (Ws) ≤ flatFee z + ∑ r, nextFee r :=
    aggregate_fee (T:=T) hn C L hc ht enable pick z
  unfold terminalGain
  linarith only [grouped,paid]

theorem recovered_integral (price : ℝ → ℝ)
    (hip : IntervalIntegrable price MeasureTheory.volume 0 1)
    (hcost : ∀ t ∈ Set.Ioo (0:ℝ) 1, flatFee t ≤ price t + now t) :
    reserve - more - changeMean - (∫ t in (0:ℝ)..1, price t) ≤
      (∫ t in (0:ℝ)..1, globalGain t) := by
  have hig := terminal_integrable hn C L hc ht (T:=T) (root) en stop (rule) (fees)
  have hic := intervalIntegrable_const (a:=(0:ℝ)) (b:=(1:ℝ))
    (μ:=MeasureTheory.volume) (c:=reserve + track frequency - more)
  obtain ⟨hio,bo⟩ := tracked_mean hn C L hc ht (T:=T) enable pick en
  obtain ⟨his,bs⟩ := switch_average hn C L hc ht (T:=T) (root)
  have dom (t : ℝ) (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
      reserve + track frequency - more ≤ globalGain t + price t + changeCost t + track (binary t) := by
    linarith only [recovered_grouped (T:=T) hn C L hc ht enable pick t en stop ht',hcost t ht']
  have i := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hic
    (((hig.add hip).add his).add hio) dom
  rw [intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_add ((hig.add hip).add his) hio,
    intervalIntegral.integral_add (hig.add hip) his,
    intervalIntegral.integral_add hig hip] at i
  linarith only [i,bo,bs]

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.recovered_integral

