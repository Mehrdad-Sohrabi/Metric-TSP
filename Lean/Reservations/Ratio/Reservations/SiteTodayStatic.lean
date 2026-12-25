import Reservations.SiteTodayGate
/-!
# Physical interleaving and parity order from the level lists (§11)

The represented sites have been omitted. Ordinary labels have their
original bands but may be chosen in coalesced connected classes. Both
directions of ordinary/spoke parity separation follow from the level
clock and the representation lemma.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {Q : Plan n m}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
local notation "ℱ" => family J A hh hc hT

def siteLevel (L : d.Schedules hx) (f : Fin m → Fin L.m) (i : Fin m) :=
  (L.site (f i)).level

structure Physical (E : Interleaved Q k) : Prop where
  sorted : IsSorted J A hh hc hT σ
  strict : StrictMono f
  off : ∀ i, f i ∉ used J A hh
  ordinary : ∀ i, Q.U i ∈ (L.step (f i)).ends
  a : ∀ i, d.band (Q.a i) = d.s (siteLevel L f i)
  b : ∀ i, d.band (Q.b i) = d.s (siteLevel L f i)
  pos : ∀ i, E.pos i = clock (siteLevel L f) (pieceLevel J A hh hc hT σ i)
  test : ∀ i, E.U i = E.A i
  child : ∀ i, E.A i = (ℱ).child (σ i.rev).1 (σ i.rev).2
  rest : ∀ i, E.B i = (ℱ).rest (σ i.rev).1 (σ i.rev).2
  all : ∀ i, E.S i = betweenEdges (E.A i) (E.B i)
  pick : ∀ i, E.edge i = repair J A hh hc hT (σ i.rev)
  layers : ∀ j ∈ J, AvailableLayer A hh j (slab A h j (E.core + fixedLinks E)) E.core

namespace Physical
variable {J A hh hc hT σ f} {E : Interleaved Q k}
  (R : Physical J A hh hc hT σ f E)

def place : Placement J A hh hc hT σ E where
  sorted := R.sorted
  atTest := Fin.revPerm
  remaining := fun i => clock (siteLevel L f) (σ i).1.val
  layers := R.layers
  tests i := R.test i.rev
  left i := by
    change E.A i.rev = _
    rw [R.child,Fin.rev_rev]
  right i := by
    change E.B i.rev = _
    rw [R.rest,Fin.rev_rev]
  all i := R.all i.rev
  pick i := by
    change E.edge i.rev = _
    rw [R.pick,Fin.rev_rev]
  after := by
    intro i j lt
    change _ ∉ cutEdges (E.U i.rev) ∧ _ ∉ cutEdges (E.U i.rev)
    rw [R.test,R.child,Fin.rev_rev]
    have lower := d.strict_price ((before_clock (siteLevel L f) (rate_order f R.strict) _ _).mp lt)
    have cell := (good J A hh hc hT (σ i)).cell
    exact ⟨cell.no_cut ((R.a j).trans_lt lower),cell.no_cut ((R.b j).trans_lt lower)⟩
  before := by
    intro i j le v ge a ha
    have pre := (after_clock (siteLevel L f) (rate_order f R.strict) _ _).mp ge
    have next := sorted_levels J A hh hc hT σ R.sorted le
    exact ordinary_avoided J A hh hc hT (σ j) ha (R.off v) (next.trans pre) (R.ordinary v)

include R in
theorem timing : Chronology E d (siteLevel L f) (pieceLevel J A hh hc hT σ) where
  ordinary := rate_order f R.strict
  pieces := increasing J A hh hc hT σ R.sorted
  a := R.a
  b := R.b
  price i := by rw [R.pick];exact repair_band J A hh hc hT (σ i.rev)
  pos := R.pos

open SpokeSchedule MultilevelSchedule in
theorem restore
    (pp : ∀ i, let M := project (R.place.visible (pieceLevel J A hh hc hT σ i)) E.core +
        pieceFrame E i
      Joined M (E.A i) ∧ Joined M (E.B i))
    (op : ∀ i, let M := project (R.place.visible (siteLevel L f i)) E.core + ordinaryFrame E i
      Joined M (Q.U i) ∧ Joined M (Q.W i) ∧ Joined M (Q.C i)) :
    R.place.schedule.Restoration :=
  R.place.restore _ _ R.timing.piece_links R.timing.ordinary_links pp op

end Physical
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Physical.place
#print axioms Reservations.Assembly.Discount.Cutoff.Physical.restore
