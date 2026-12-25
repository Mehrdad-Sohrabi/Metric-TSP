import Reservations.SpokeAdvanceSlotCount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Greedily assign the required number of distinct positions to
each edge, avoiding every position used by its neighbors. -/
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

theorem assign (R : Light L S) (big : ∀ i ∈ S, Strong L i) :
    ∃ colors : Fin L.m → Finset (Fin 40), (∀ i ∈ S, (colors i).card = slots L i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ colors i, t ∈ colors j →
        Disjoint (sockets L 0.025 i) (sockets L 0.025 j) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · subst S; exact ⟨fun _ => ∅,by simp⟩
    have sub := erase_subset i S
    have light : Light L (S.erase i) :=
      ⟨⟨R.active.band,fun _ h => R.active.good _ (sub h),fun _ h => R.active.ready _ (sub h)⟩,
        fun _ h => R.anchor _ (sub h),fun _ h => R.small _ (sub h)⟩
    obtain ⟨c,size,ok⟩ := ih (S.erase i) (erase_ssubset hi) light (fun _ hj => big _ (sub hj))
    let used := (adjacent L S i).biUnion c
    have weight : used.card ≤ ∑ j ∈ adjacent L S i, slots L j := by
      refine card_biUnion_le.trans_eq (sum_congr rfl ?_)
      exact fun j hj => size j (mem_filter.mp hj).1
    have room : slots L i ≤ (univ \ used).card := by
      rw [card_sdiff_of_subset (subset_univ used),card_univ,Fintype.card_fin]
      have bound := R.closed_cost hi (big _ hi)
      omega
    obtain ⟨C,free,count⟩ := exists_subset_card_eq room
    have safe (j) (hj : j ∈ S) (ne : j ≠ i) (t : Fin 40) (ht : t ∈ C) (mem : t ∈ c j) :
        Disjoint (sockets L 0.025 i) (sockets L 0.025 j) := by
      by_contra conflict
      exact (mem_sdiff.mp (free ht)).2 (mem_biUnion.mpr
        ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,conflict⟩,mem⟩)
    refine ⟨fun j => if j = i then C else c j,?_,?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j
        simpa using count
      simp only [ite_eq_right eq]
      exact size _ (mem_erase.mpr ⟨eq,hj⟩)
    intro j hj k hk ne t tj tk
    by_cases ji : j = i
    · subst j
      simp only [eq_self,ite_true,if_neg ne.symm] at tj tk
      exact safe k hk ne.symm t tj tk
    by_cases ki : k = i
    · subst k
      simp only [eq_self,ite_true,if_neg ne] at tj tk
      exact (safe j hj ne t tk tj).symm
    simp only [if_neg ji,if_neg ki] at tj tk
    exact ok j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne t tj tk

theorem count_colors (colors : Fin L.m → Finset (Fin 40))
    (size : ∀ i ∈ S, (colors i).card = slots L i) (pay : Fin L.m → ℝ) :
    (∑ t, ∑ i ∈ S.filter (fun i => t ∈ colors i), pay i) =
      ∑ i ∈ S, (slots L i:ℝ) * pay i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_filter]
  have keep : univ.filter (fun t => t ∈ colors i) = colors i := by ext; simp
  rw [keep,sum_const,size i hi,nsmul_eq_mul]

end Light
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Light.assign
