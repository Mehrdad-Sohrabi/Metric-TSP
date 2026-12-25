import Reservations.SiteTodayStatic
/-!
# Quotient labels and net completion prices (§11)

A quotient can choose a new best attachment outside the old tree.
Such a relabeling is charged in the difference of the complete
graph prices. Both sides include their own reservation savings.
The existing, more literal, multiset comparison is a special case.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {Q : Plan n m}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "δ" => Windows.clipped d

def netPrice (d : Bands c x) (Q : Plan n m) (G : Edges n) :=
  cost (Windows.clipped d) G - ordinarySavings Q x (Windows.clipped d)

def Paid (W : Realized L T) (Y : ℤ → Piece n → Labels n) (released : ℝ)
    (E : Interleaved Q k) : Prop :=
  netPrice d Q (beforeRepairs E) + (ℬ).reductions ≤
    netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice + released

structure Repriced (W : Realized L T) (Y : ℤ → Piece n → Labels n) (released : ℝ) where
  m : ℕ
  k : ℕ
  plan : Plan n m
  extra : Interleaved plan k
  switches : MultilevelSchedule extra
  e : Fin k ≃ (ℱ).Index
  agree : (ℱ).Matches switches e
  price : ∀ i, switches.Budget x (δ) i ((ℱ).units e i) ((ℱ).widthsAt e i) ((ℬ).atTime (e i))
  restore : switches.Restoration
  paid : Paid J A hh hc hT W Y released extra

variable {J A hh hc hT} {W : Realized L T} {Y : ℤ → Piece n → Labels n} {released : ℝ}

def Reattachment.toRepriced (R : Reattachment J A hh hc hT W Y released) :
    Repriced J A hh hc hT W Y released where
  m := R.m
  k := R.k
  plan := R.plan
  extra := R.extra
  switches := R.switches
  e := R.e
  agree := R.sides
  price := R.completePlan.price
  restore := R.restore
  paid := by
    have eq := congrArg (cost (δ)) R.complete
    rw [cost_add,cost_add,exact_spokes J A hh hc hT] at eq
    unfold Paid netPrice
    linarith only [R.recovered,eq]

variable {σ : Fin k ≃ (family J A hh hc hT).Index} {E : Interleaved Q k}
  {f : Fin m → Fin L.m}

def Physical.invoice (R : Physical J A hh hc hT σ f E) (restore : R.place.schedule.Restoration)
    (bound : Paid J A hh hc hT W Y released E) : Repriced J A hh hc hT W Y released where
  m := m
  k := k
  plan := Q
  extra := E
  switches := R.place.schedule
  e := σ
  agree := fun i => ⟨R.place.left i,R.place.right i⟩
  price := fun i => priced J A hh hc hT σ
    (fun j => ⟨R.place.left j,R.place.right j⟩) i rfl
      (R.place.tests i) (R.place.all i) (R.place.pick i)
  restore := restore
  paid := bound

theorem Repriced.gain (R : Repriced J A hh hc hT W Y released) :
    (ℬ).total ≤ (ℱ).improvement W R.plan R.e ((ℬ).atTime ∘ R.e)
      (beforeRepairs R.extra) ((ℱ).edited Y) + released := by
  have p := R.paid
  unfold Paid netPrice at p
  unfold ContactFamily.improvement
  linarith only [p,(ℬ).comparison R.e]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Repriced.gain
#print axioms Reservations.Assembly.Discount.Cutoff.Physical.invoice
#print axioms Reservations.Assembly.Discount.Cutoff.Reattachment.toRepriced
