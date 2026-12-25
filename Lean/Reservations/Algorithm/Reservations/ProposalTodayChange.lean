import Reservations.ProposalTodayLow
import Reservations.ProposalTodayExterior
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Signed change at actual removed ends

The change is nonpositive on every high and medium end, and on low
ends that receive no supplementary portion. On other low ends it
is at most half the supplementary credit in the arrival units.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands HeadT1 HeadPole Column
open Exterior.Proposals.Small.Survivor (target target_le)
open Bands.Schedules Assembly
set_option maxHeartbeats 3900000
set_option maxRecDepth 6600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x}
  (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

theorem change_le_half (ok : FinalCredit C L m en)
    {U} (hU : U ∈ L.removals) (ha : a U ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : m U - target (Grid.excess x U) (a U) (m U) ≤ s) :
    changeAt C L en m a U ≤ (gamma:ℝ)*s/2 := by
  have hh := gain_step (e:=Grid.excess x U) (m:=target (Grid.excess x U) (a U) (m U))
    (sub_nonneg.mpr (target_le (Grid.excess x U) (a U) (m U))) ha
  rw [add_comm _ (_ - _),sub_add_cancel] at hh
  rw [changeAt]
  linarith only [hh,mul_le_mul_of_nonneg_left hs gamma_nn,
    mul_le_mul_of_nonneg_left (enlarged_lo C L en m ok hU) gamma_nn]

end Reservations.Laminar.HeadSite.Access

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
set_option maxHeartbeats 200000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (C : ChildTrees D) (L : D.Schedules hx) (rx : RationalData x)
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
local notation "B" => supplement L rx
local notation "𝕒" => rateMap (L:=L) (bonusRate L rx)
variable (en : Piece (n+1) → Prop)
variable (ok : Laminar.HeadSite.Access.FinalCredit C L
  ((fundedRequests L p q t l w).extraAt ((supplement L rx).pair rx) (supplement L rx).inc) en)

include ok in
theorem nonlow_change (ht : HighDirections L t)
    {i : Fin L.m} (hz : (k0:ℝ) ≤ (L.trial i).z)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    changeAt C L en ((𝒵).extraAt ((B).pair rx) (B).inc) (𝕒) U ≤ 0 := by
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  exact change_nonpos C L en _ _ ok hm
    (Exterior.Proposals.Small.Survivor.simple_target (nonlow_simple L rx (p:=p) (q:=q) (l:=l) (w:=w) ht hz hu))

include ok in
theorem low_change (hq : LowDirections L rx q)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) (full : (L.localPlan (L.site i)).Full)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    changeAt C L en ((𝒵).extraAt ((B).pair rx) (B).inc) (𝕒) U ≤
      (gamma:ℝ)*((B).inc i U + (B).mate i U)/2 := by
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  have ha : 𝕒 U ∈ Set.Icc (0:ℝ) 1 := by
    rw [rateMap_eq _ i hu]
    exact bonusRate_range L rx i U
  refine change_le_half C L en _ _ ok hm ha ?_
  have hh := low_request L rx p t l w hq hz full hu
  have hn : 0 ≤ (B).inc i U + (B).mate i U :=
    add_nonneg (freeOutput_bounds L i U).1 (supplement_bound L rx i U).1
  exact sub_le_iff_le_add'.mpr (le_trans (by
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right hn) hh)
    (add_le_add (assigned_target_floor L rx hz hu _) le_rfl))

end Reservations.Assembly
#print axioms Reservations.Assembly.nonlow_change
#print axioms Reservations.Assembly.low_change
