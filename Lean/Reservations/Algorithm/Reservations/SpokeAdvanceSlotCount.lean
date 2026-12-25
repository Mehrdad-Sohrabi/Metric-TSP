import Reservations.SpokeAdvanceSlots
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A closed neighborhood requests at most forty positions. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
variable {pay : Fin L.m → ℝ}
local notation "amt" => Early.Concentration.amount
local notation "raw" => Early.Concentration.totalAt
local notation "levy" => Early.Concentration.levy

open Bands.Region.Schedule

namespace Light

theorem neighbor_cost {N : ℕ} (h : ∀ j ∈ incidentAt L S K, slots L j ≤ N)
    (hi : i ∈ incidentAt L S K) :
    (∑ j ∈ (incidentAt L S K).erase i, slots L j) ≤
      ((incidentAt L S K).card - 1) * N := by
  have le : (∑ j ∈ (incidentAt L S K).erase i, slots L j) ≤
      ∑ _j ∈ (incidentAt L S K).erase i, N :=
    sum_le_sum fun j hj => h j (mem_of_mem_erase hj)
  rw [sum_const,card_erase_of_mem hi,smul_eq_mul] at le
  exact le

variable (R : Light L S)
include R

theorem closed_cost (hi : i ∈ S) (big : Strong L i) :
    slots L i + (∑ j ∈ adjacent L S i, slots L j) ≤ 40 := by
  obtain ⟨X,Y,ne,eq,one,_⟩ := R.strong_pair hi big
  have x : X ∈ sockets L 0.025 i := by rw [eq]; exact mem_insert_self ..
  have y : Y ∈ sockets L 0.025 i := by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have xm : i ∈ incidentAt L S X := mem_filter.mpr ⟨hi,x⟩
  have ym : i ∈ incidentAt L S Y := mem_filter.mpr ⟨hi,y⟩
  have sub : adjacent L S i ⊆ (incidentAt L S X).erase i ∪ (incidentAt L S Y).erase i := by
    intro j hj
    obtain ⟨hj,share⟩ := mem_filter.mp hj
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨K,hk,hK⟩ := not_disjoint_iff.mp share
    rw [eq,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨ji,mem_filter.mpr ⟨hj,hK⟩⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨ji,mem_filter.mpr ⟨hj,hK⟩⟩)
  have bound : (∑ j ∈ adjacent L S i, slots L j) ≤
      (∑ j ∈ (incidentAt L S X).erase i, slots L j) +
      (∑ j ∈ (incidentAt L S Y).erase i, slots L j) := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
    exact (Nat.le_add_right _ _).trans sum_union_inter.le
  have x3 := R.small_end hi x one
  have y5 := R.at_most_five hi y ((R.point_loss hi y).trans_lt (R.small _ hi))
  have ex := neighbor_cost (N:=10) (fun _ _ => ten _ _) xm
  have ey := neighbor_cost (N:=10) (fun _ _ => ten _ _) ym
  by_cases five : 5 ≤ (incidentAt L S Y).card
  · have low (j) (hj : j ∈ incidentAt L S Y) : slots L j ≤ 4 := by
      obtain ⟨h,k⟩ := mem_filter.mp hj
      apply four_slots
      linarith only [R.high_five h k five,R.point_loss h k]
    have a := low i ym
    have b := neighbor_cost low ym
    omega
  by_cases four : 4 ≤ (incidentAt L S Y).card
  · have low (j) (hj : j ∈ incidentAt L S Y) : slots L j ≤ 5 := by
      obtain ⟨h,k⟩ := mem_filter.mp hj
      exact five_slots ((R.expensive h k four).trans (R.point_loss h k))
    have a := low i ym
    have b := neighbor_cost low ym
    omega
  by_cases three : 3 ≤ (incidentAt L S X).card
  · obtain ⟨a,h⟩ := R.three_load hi x one three
    have b := neighbor_cost h xm
    omega
  have a := ten L i
  omega

end Light
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Light.closed_cost
