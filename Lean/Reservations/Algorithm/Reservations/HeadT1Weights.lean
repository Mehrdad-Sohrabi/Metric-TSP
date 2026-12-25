import Reservations.HeadT1Clear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Reindexing chain losses by the grid members of §8
Only a proper cell avoiding the root can contribute. An extra singleton
has zero excess by the subtour degree equality. The distribution factor
therefore uses the original cut at the same member as the allowances.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 3200000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n
local notation "𝔽" => ofBands (𝔇) 𝕟

def memberLoss (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)
    (U : Finset (Fin (n+1))) : ℝ :=
  if h : U ∈ (𝔽).sets then
    Child.distribution (Grid.excess x U) * lossAt 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 ⟨U,h⟩
  else 0

theorem memberLoss_at (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)
    (U : (𝔽).Node) :
    memberLoss hc hx C ht W U.val =
      cellWeight 𝕟 𝕣 U * lossAt 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 U := by
  unfold memberLoss
  rw [dite_eq_left U.property]
  by_cases hr : 𝕣 ∈ U.val
  · rw [lossAt_root 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 U hr,mul_zero,mul_zero]
  have hne : U.val ≠ univ := fun h => hr (h.symm ▸ mem_univ 𝕣)
  have hn : 0 ≤ cutSum x U.val - 2 :=
    sub_nonneg.mpr (hx.2.2 U.val ((𝔽).ne _ U.property) hne)
  rw [cellWeight,cutSum_splitPoint_lift 𝕣 _ hr,max_eq_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 154) hn),Child.distribution,Grid.excess,ite_eq_right hne]

theorem memberLoss_off (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)
    {U : Finset (Fin (n+1))} (hu : U ∉ members c) :
    memberLoss hc hx C ht W U = 0 := by
  unfold memberLoss
  split
  · rename_i h
    by_cases he : U = univ
    · rw [Grid.excess,ite_eq_left he]
      norm_num [Child.distribution]
    rcases (mem_ofBands (𝔇) 𝕟).mp h with ⟨i,hi⟩ | eq | ⟨v,eq⟩
    · exact (hu ((shifted_cell hc (𝔇) he).mp hi).1).elim
    · exact (he eq).elim
    subst U
    rw [Grid.excess,ite_eq_right he,hx.2.1 v]
    norm_num [Child.distribution]
  exact rfl

theorem losses_members (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) :
    losses hc hx C ht W = ∑ U ∈ members c, memberLoss hc hx C ht W U := by
  calc
    _ = ∑ U : (𝔽).Node, memberLoss hc hx C ht W U.val :=
      sum_congr rfl fun U _ => (memberLoss_at hc hx C ht W U).symm
    _ = ∑ U ∈ (𝔽).sets, memberLoss hc hx C ht W U :=
      (sum_subtype (𝔽).sets (fun _ => Iff.rfl) (memberLoss hc hx C ht W)).symm
    _ = ∑ U, memberLoss hc hx C ht W U :=
      sum_subset (subset_univ _) fun U _ hu => by rw [memberLoss,dite_eq_right hu]
    _ = _ := (sum_subset (subset_univ _) fun U _ hu => memberLoss_off hc hx C ht W hu).symm

end Reservations.Review.Initial
