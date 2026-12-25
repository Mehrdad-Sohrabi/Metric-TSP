import Reservations.SiteHeadBalance
import Reservations.SiteHeadCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Separating site costs and remaining parents
At a removed parent the selection can use an arbitrary admissible
subamount of its incident pool. All other losses remain attached to
the actual weighted matrix of each surviving parent.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (m : Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "Δ" => siteDelta hn C L hc hK (T := T)

theorem root_zero (P : d.Region) (hr : 𝕣 ∈ P.P) :
    site_secondCost hn C L hc hK (T := T) W 𝕣 P = 0 := by
  have h (f : Fin (Fintype.card C.Edge) → Bool → ℕ → ℝ) :
      visits hn C W 𝕣 P f = 0 := by
    unfold visits
    refine sum_eq_zero fun j _ => ?_
    split
    · rfl
    rename_i hcl
    refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
    split
    · rename_i hi
      have hf := reached_free hn C W 𝕣 j b hcl i
      rw [hi] at hf
      exact (hf hr).elim
    rfl
  unfold site_secondCost incoming kept
  simp only [h,sum_const_zero,sub_self]

theorem root_delta (P : d.Region) (hr : 𝕣 ∈ P.P) : Δ P ≤ 0 := by
  rw [siteDelta,root_zero hn C L hc hK P hr,mul_zero]
  exact add_nonpos (sub_nonpos.mpr (localExtra_sum_nn L P)) (best_nonpos L P)

theorem removed_delta (ok : ValidCredit C L m) (P : d.Region) (ha : P.P ∈ L.removals) :
    Δ P ≤ siteDebit C m P.P := by
  obtain ⟨hm,hm',he⟩ := ok P.P ha
  have hs : 0 ≤ savings L P := sum_nonneg fun U _ => saved_nn (P.outer_nn hx U) _
  by_cases hr : 𝕣 ∈ P.P
  · exact (root_delta hn C L hc hK P hr).trans (add_nonneg
      (mul_nonneg head_nn (by linarith only [hm,hm'])) (surcharge_nn _ _))
  rcases hm.eq_or_lt with h|h
  · rw [siteDebit,← h,surcharge,ite_eq_right (lt_irrefl _),zero_div,sub_zero,add_zero]
    exact (removed_full hn C L hc hK P ha).trans (sub_le_self _ hs)
  have hg := he.resolve_left h.ne'
  unfold siteDebit
  rw [surcharge,ite_eq_left h]
  refine (removed_half hn C L hc hK P hr ha hm' hg).trans ?_
  exact (sub_le_self _ hs).trans (add_le_add le_rfl (le_max_right _ _))

def surviving (P : d.Region) :=
  if P.P ∈ L.removals then 0 else Δ P

theorem sum_delta (ok : ValidCredit C L m) :
    (∑ P : d.Region, P.price * Δ P) ≤
    (∑ P : d.Region, P.price * surviving hn C L hc hK (T := T) P) +
    (∑ U ∈ members c ∩ L.removals, birth hc d.u U * siteDebit C m U) := by
  let f (U : Piece (n+1)) := if U ∈ L.removals then siteDebit C m U else 0
  have hu : univ ∉ L.removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ (L.removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ L.removals, birth hc d.u U * siteDebit C m U) =
      ∑ P : d.Region, P.price * f P.P := by
    rw [← sum_birth hc d f (by simp [f,hu]),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]
  rw [hb,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  unfold surviving f
  split
  · rename_i ha
    rw [zero_add]
    exact removed_delta hn C L hc hK m ok P ha
  rw [add_zero]

end Reservations.Laminar.HeadSite

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4200000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

def survivingBalance (β : ℝ) :=
  (∑ P : (𝔇).Region, P.price * surviving 𝕟 C 𝕃 hc ht (T := K₀) P) -
  (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) -
  (poleCost:ℝ)*(3/2-β+precision)

theorem site_surviving {m : Piece (n+1) → ℝ} (ok : ValidCredit C 𝕃 m) (β : ℝ) :
    siteBalance hc hx C ht β ≤ survivingBalance hc hx C ht β +
      (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * siteNet C 𝕃 𝕣 m U) := by
  have h₁ := sum_delta 𝕟 C 𝕃 hc ht (T := K₀) m ok
  have h₂ := sum_le_sum (s := members c ∩ (𝕃).removals)
    fun _ hU => site_transfer C 𝕃 𝕣 m hc ok hU
  rw [sum_add_distrib] at h₂
  unfold siteBalance survivingBalance removedChange
  linarith only [h₁,h₂]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.site_surviving
