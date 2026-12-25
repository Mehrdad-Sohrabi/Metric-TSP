import Reservations.WallRebate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
The access price can be compared one paid row at a time with the
actual terminal share. A row erased in the access plan owes no old
share. Every unit that it now carries can fund the new prices.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands HeadT1 ChainWalls
set_option maxHeartbeats 1700000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
  (root : Fin n) (en stop : Piece n → Prop) (rule : RetRule n)
  (fee : (Piece n → Prop) → Finset (Piece n) → ℝ)
local notation "E" => everyEdge d hx
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "guided" => (fun j b => guide d (M j b))
local notation "prior" => prefixCost hn C (E) hc ht (T:=T) (W) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "restored" => recover hn C L hc ht (T:=T) root en stop
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "entryCost" => prefixBound hn C (E) hc ht (T:=T) (W) root


def terminalShare (z : ℝ) (r : HeadTripod.Rows C) :=
  M r.1 r.2 (starW hn (keep:=procKeep x root rule z) (adjOf C r.1) (guide d (M r.1 r.2)) r.2).val

local notation "held" => terminalShare hn C hc ht (T:=T) (hx:=hx) root rule

def rowGain (z : ℝ) (r : HeadTripod.Rows C) :=
  entryCost r.1 r.2 + restored r -
    ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * (((C.fullPrescription T).links (E) hc ht).ledger.m (castPd r.1) - held z r)

local notation "gain" => rowGain hn C L hc ht (T:=T) root en stop rule

theorem erased_gain (z : ℝ) (r : HeadTripod.Rows C)
    (off : eraseAt (T:=T) C L root en stop (castPd r.1,r.2)) :
    ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * held z r ≤ gain z r := by
  have hr := recover_row hn C L hc ht (T:=T) root en stop r
  rw [muteBound,ite_eq_left off] at hr
  unfold rowGain
  linarith only [hr]

theorem kept_gain (z : ℝ) (r : HeadTripod.Rows C)
    (on : ¬ eraseAt (T:=T) C L root en stop (castPd r.1,r.2))
    (alive : ¬ Cleared C root r.1) :
    ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * (held z r -
      (volume (adjOf C r.1) - spent hn C L hc ht (T:=T) root r)) ≤ gain z r := by
  have hr := recover_row hn C L hc ht (T:=T) root en stop r
  rw [muteBound,ite_eq_right on,prefix_spent hn C L hc ht (T:=T) root r,ite_eq_right alive] at hr
  unfold rowGain
  rw [prefix_spent hn C L hc ht (T:=T) root r,ite_eq_right alive,
    paid_volume,ite_eq_left (every_accept _),paid_price]
  linarith only [hr]

theorem cleared_gain (z : ℝ) (r : HeadTripod.Rows C)
    (cl : Cleared C root r.1) :
    ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) * held z r ≤ gain z r := by
  have hr := recover_row hn C L hc ht (T:=T) root en stop r
  unfold muteBound prefixBound at hr
  rw [ite_eq_left cl,ite_self] at hr
  unfold rowGain prefixBound
  rw [ite_eq_left cl]
  linarith only [hr]

def terminalGain (z : ℝ) :=
  (∑ r, gain z r) - fee (procKeep x root rule z) (procWalls x root rule z)

local notation "netRow" => terminalGain hn C L hc ht (T:=T) root en stop rule fee

theorem terminal_eq (z : ℝ) :
    netRow z = prior + (∑ r, restored r) - lossAt (procKeep x root rule z) (guided) root -
      fee (procKeep x root rule z) (procWalls x root rule z) := by
  unfold terminalGain rowGain
  rw [sum_sub_distrib,sum_add_distrib]
  have first : (∑ r : HeadTripod.Rows C, entryCost r.1 r.2) = prior := by
    rw [Fintype.sum_prod_type] <;> rfl
  have last : (∑ r : HeadTripod.Rows C, ((C.fullPrescription T).links (E) hc ht).s (castPd r.1) *
      (((C.fullPrescription T).links (E) hc ht).ledger.m (castPd r.1) - held z r)) =
      lossAt (procKeep x root rule z) (guided) root := by
    rw [Fintype.sum_prod_type] <;> rfl
  rw [first,last]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.erased_gain
#print axioms Reservations.Laminar.HeadSite.Access.kept_gain
#print axioms Reservations.Laminar.HeadSite.Access.terminal_eq
