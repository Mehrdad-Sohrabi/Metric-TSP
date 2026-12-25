import Reservations.WallChainGrouped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single discounted-chain budget for the whole integral. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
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
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (root) (rule) z
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "sp" => arrival hc d.u
local notation "chosen" => fixed (T:=T) hn C L hc ht enable pick (K)
local notation "fee" => unitFee (T:=T) hn C L hc ht enable pick (K)
local notation "massAt" => HeadTripod.lands (T:=T) C (E) hc ht (root)
local notation "weights" => commonW (T:=T) C (E) hc ht (root)
local notation "dest" => landing (T:=T) hn C L hc ht enable pick z
local notation "rowsAt" => incomingRows (T:=T) hn C L hc ht enable pick z
local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "rows" => HeadTripod.Rows C

local notation "M" => shares C (E) hc ht (T:=T) (root)
local notation "W" => siteWeights C L hc ht (T:=T) (root)
local notation "sch" => switchRow hn C L hc ht (T:=T) (root) z

local notation "prior" => siteHead (T:=T) hn C L hc ht enable pick z

local notation "prev" => referencePremium (T:=T) hn C L hc ht enable pick z
local notation "nextFee" => terminalPremium (T:=T) hn C L hc ht enable pick z

local notation "changeCost" => switchTotal hn C L hc ht (T:=T) (root)
local notation "changeMean" => switchMean hn C L hc ht (T:=T) (root)

local notation "flatFee" => fixedBase (T:=T) hn C L hc ht enable pick
local notation "refBill" => referenceBill (T:=T) hn C L hc ht enable pick

variable (en stop : Piece (n+1) → Prop) (A : Finset d.Region)
local notation "stepValue" => prefixMajorant hn C (E) hc ht (T:=T) (W) (root)
local notation "start" => prefixBound hn C (E) hc ht (T:=T) (W) (root)
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z
local notation "credit" => directCredit hn C L hc ht (T:=T) en stop (rule) z
local notation "globalGain" => terminalGain hn C L hc ht (T:=T) (root) en stop (rule) (fees)
local notation "rest" => univ \ originalRows C A
local notation "unclaimed" => univ \ originalRows C A
local notation "used" => spent hn C L hc ht (T:=T) (root)
local notation "charge" => chainCharge hn C L hc ht (T:=T)
local notation "slack" => surcharge (T:=T) hn C L hc ht
local notation "more" => schedCost (T:=T) hn C L hc ht
local notation "reserve" => chainReserve (T:=T) hn C L hc ht en A
local notation "allow" => chainUncertain (T:=T) hn C L hc ht en A


theorem base_integrable : IntervalIntegrable (flatFee) MeasureTheory.volume 0 1 := by
  have flat : Retention.FallsBetween (keepBreaks x (root)) (flatFee) := by
    intro t u _ tu _ free
    unfold fixedBase
    rw [procWalls_const x (root) (rule) tu free]
  refine flat.integrable (lo:=0) ?_
  intro t _
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  refine sum_nonneg fun D hd => ?_
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR t hd
  obtain ⟨P,hP⟩ := wall_region (T:=T) hn C L hc ht enable pick t hd
  rw [← hP]
  exact mul_nonneg (base_nn hc (root) P (by rwa [hP])) (HeadPole.parent_excess_nn P hx)

theorem routed_integral {v : ℝ}
    (held : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ P ∈ A, procKeep x (root) (rule) t P.P)
    (claimed : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      v ≤ ∑ P ∈ A, directCredit hn C L hc ht (T:=T) en stop (rule) t P) :
    v - paidExtra (T:=T) hn C L hc ht en - changeMean - (∫ t in (0:ℝ)..1, flatFee t) ≤
      (∫ t in (0:ℝ)..1, globalGain t) := by
  have hip := base_integrable (T:=T) hn C L hc ht enable pick
  have hig := terminal_integrable hn C L hc ht (T:=T) (root) en stop (rule) (fees)
  have hic := intervalIntegrable_const (a:=(0:ℝ)) (b:=(1:ℝ))
    (μ:=MeasureTheory.volume) (c:=v + reserve)
  obtain ⟨hio,bo⟩ := unclaimed_average hn C L hc ht (T:=T) en A
  obtain ⟨his,bs⟩ := switch_average hn C L hc ht (T:=T) (root)
  have dom (t : ℝ) (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
      v + reserve ≤ globalGain t + flatFee t + changeCost t + (allow) t :=
    (add_le_add (claimed t ht') le_rfl).trans
      (grouped_chain (T:=T) hn C L hc ht enable pick t en stop A ht'.1 (held t ht'))
  have i := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hic
    (((hig.add hip).add his).add hio) dom
  rw [intervalIntegral.integral_const,sub_zero,one_smul,
    intervalIntegral.integral_add ((hig.add hip).add his) hio,
    intervalIntegral.integral_add (hig.add hip) his,
    intervalIntegral.integral_add hig hip] at i
  linarith only [i,bo,bs]


theorem chain_integral {v : ℝ}
    (held : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ P ∈ A, procKeep x (root) (rule) t P.P)
    (claimed : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      v ≤ ∑ P ∈ A, directCredit hn C L hc ht (T:=T) en stop (rule) t P) :
    v - more - changeMean - (∫ t in (0:ℝ)..1, flatFee t) ≤
      (∫ t in (0:ℝ)..1, globalGain t) := by
  refine le_trans ?_ (routed_integral (T:=T) hn C L hc ht enable pick en stop A held claimed)
  exact sub_le_sub (sub_le_sub (sub_le_sub le_rfl (paidExtra_le (T:=T) hn C L hc ht en))
    le_rfl) le_rfl

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.routed_integral
#print axioms Reservations.Laminar.ChainWalls.chain_integral
