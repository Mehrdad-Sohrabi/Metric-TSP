import Reservations.SiteTodayFamily
import Reservations.SpokePiecePayment
import Reservations.JointSpokeTotal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Instantiation for the exact selected sites and per-level losses of §11

All network inputs are determined by the actual charges. In particular
a group with no good contact is handled by the cut identity for its own
component, with no hypothesis concerning its size.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget PriceIntervals
set_option maxHeartbeats 3500000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {rx : RationalData x} {j : ℤ} {K : Piece (n+1)}
    {t : ℝ} {T : Labels (n+1)}

theorem actual_piece (w : Band D j t) (z : Located L j t K) :
    LocalPiece L rx j (fibre L t (contacts L rx j).contacts K) (z.chart w) where
  actual := filter_subset _ _
  contains := by
    intro a ha
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    obtain ⟨hi,hv⟩ := (contacts L rx j).mem_contacts.mp ha
    exact part_member w (mem_filter.mp hi).2 (mem_filter.mp (members L hv).1).1 eq
  final := by
    intro a ha
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    obtain ⟨hi,hv⟩ := (contacts L rx j).mem_contacts.mp ha
    exact final w (mem_filter.mp hi).2 (mem_filter.mp (members L hv).1).1 eq
  low := by
    intro a ha V _ W _ h
    have lev : (L.site a.1).level = j :=
      (mem_filter.mp ((contacts L rx j).mem_contacts.mp (mem_filter.mp ha).1).1).2
    obtain ⟨ne,e,hm⟩ := h
    obtain ⟨he,hc⟩ := mem_inter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hc
    exact ⟨ne,e,mem_inter.mpr ⟨he,mem_filter.mpr ⟨h₁,h₂.trans_le (by rw [lev];exact w.2)⟩⟩⟩
  connected := z.connected
  nonempty := z.ne w

def board (L : D.Schedules hx) (rx : RationalData x) (full : ∀ R, (L.localPlan R).Full)
    (j : ℤ) : Board L j where
  P := contacts L rx j
  level := fun _ hi => (mem_filter.mp hi).2
  stays := fun _ he => (mem_filter.mp (members L ((contacts L rx j).mem_contacts.mp he).2).1).1
  excess := fun _ he => (weight_and_loss L rx full
    (j:=j) (mem_filter.mpr ((contacts L rx j).mem_contacts.mp he))).1
  supply := fun w _ z _ hv => (actual_piece (rx:=rx) w z).incidence full hv

variable (L rx) (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)

def vPrice (j : ℤ) := ∑ V ∈ (contacts L rx j).contacts.image Prod.snd,
  max (PieceBudget.excess x V - 0.045) 0

def losses (full : ∀ R, (L.localPlan R).Full) (j : ℤ) (a : PriceIntervals.Cell) : ℝ :=
  if hh : cutoff a ∈ Set.Ioc 0 0.07204 then
    (board L rx full j).burden (window D j hh) else 0

theorem v_nonnegative (j) : 0 ≤ vPrice L rx j :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem losses_nonnegative (j) (a) : 0 ≤ losses L rx full j a := by
  rw [losses]
  split
  · exact Board.burden_nn _ _
  exact le_rfl

variable {L rx}
local notation "ℱ" => family (levels L rx) (board L rx full)
local notation "ℬ" => networks (levels L rx) (board L rx full)

theorem realized {a : PriceIntervals.Cell} (hh : cutoff a ∈ Set.Ioc 0 0.07204) :
    let F := ℱ hh hc hT
    let B := ℬ hh hc hT
    (∀ j, (B.rows j).sites = (contacts L rx j).sites) ∧
    (∀ j, ∀ i ∈ (B.rows j).sites, (B.rows j).weight i = highLargeInc L i) ∧
    (∀ j : ↥F.levels, (B.net j).lost ≤ 1.10 * losses L rx full j a + 0.55 * vPrice L rx j) := by
  obtain ⟨sites,wt,bound⟩ := actual_networks (levels L rx) (board L rx full) hh hc hT
  refine ⟨sites,fun j i _ => (wt j i).trans (weights_sum L i),fun j => ?_⟩
  rw [losses,dite_eq_left hh]
  exact bound j

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.realized
