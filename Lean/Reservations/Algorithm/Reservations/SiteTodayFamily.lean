import Reservations.SiteTodayTiming
import Reservations.SpokeS5
/-!
# One simultaneous family at all selected levels (§11)

At a given cutoff the scheduled pieces are exactly the pieces in the
replacement calculation. The represented sites are the actual positive
degree sites in the Kruskal forest.  All levels use the same original
tree. The level weights are independent of the choice of cutoff.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {j : ℤ} {K : Piece n} {h : ℝ}

section
variable [NeZero n] (J : Finset ℤ) (A : ∀ j, Board L j)
    (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)

def family (J : Finset ℤ) (A : ∀ j, Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) : ContactFamily L T where
  levels := J
  h := fun _ => h
  contacts := fun j => (A j).seeds hh
  child := fun j => (A j).anchor hh
  widths := fun _ _ => hh
  free := fun j _ _ hi => (A j).free hh hi
  valid := by
    intro j _ K hK
    rw [(A j).reach_select hh hT] at hK
    have r := (A j).valid hh hc hK
    exact ⟨r.cell,r.subset,r.remains,r.joins⟩

local notation "ℱ" => family J A hh hc hT

theorem selects (j : ℤ) : (ℱ).pieces j = (A j).due hh :=
  (A j).reach_select hh hT

def bundle (J : Finset ℤ) (A : ∀ j, Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (j : ℤ) :=
  (A j).arrange hh _ (selects J A hh hc hT j)

def networks (J : Finset ℤ) (A : ∀ j, Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) :
    ContactFamily.Networks (family J A hh hc hT) where
  net := fun j => (bundle J A hh hc hT j).net
  rows := fun j => (bundle J A hh hc hT j).row
  index := fun j => (bundle J A hh hc hT j).index
  schedule := fun j => (bundle J A hh hc hT j).scheduled
  timely := fun j => (bundle J A hh hc hT j).timely
  bounded := fun j => (bundle J A hh hc hT j).bounded
  removed := fun j => ((A j).data hh).forest.card - (A j).represented hh
  represented := fun j => (A j).represented hh
  count := by
    intro j
    rw [(bundle J A hh hc hT j).forest]
    exact Nat.sub_add_cancel card_image_le
  smaller := by
    intro j
    rw [(bundle J A hh hc hT j).sites]
    exact (A j).represented_le hh

local notation "ℬ" => networks J A hh hc hT

theorem actual_networks :
    (∀ j, ((ℬ).rows j).sites = (A j).P.sites) ∧
    (∀ j, ∀ i, ((ℬ).rows j).weight i = ∑ V ∈ (A j).P.children i, (A j).P.wt i V) ∧
    (∀ j : ↥(ℱ).levels, ((ℬ).net j).lost ≤ 1.10*(A j).burden (window d j hh) + 0.55*(A j).reserve) :=
  ⟨fun j => (bundle J A hh hc hT j).sites,fun j => (bundle J A hh hc hT j).weight,
    fun j => (bundle J A hh hc hT j).loss⟩
end
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.actual_networks
