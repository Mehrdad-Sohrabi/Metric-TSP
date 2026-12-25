import Reservations.ProposalTodayFraction
import Reservations.SiteActivation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Activation at an actual directed incoming mass

At a small removed member with a positive request, enlarge the available
credit to the actual support, truncated at two. This is within the range
of the ordinary estimate. Use the smallest mixing fraction attaining
the target. Keep the exact signed change for the arrival ledger.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column HeadTripod
open Exterior.Proposals.Small.Survivor
open Bands.Schedules Assembly
set_option maxHeartbeats 3900000
set_option maxRecDepth 6600

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x}
  (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "E" => Grid.excess x

def enlarged (U : Piece (n+1)) :=
  if 0 < m U ∧ E U ≤ 0.24 then min 2 (support C L 𝕣 en U) else m U

local notation "𝕀" => enlarged C L en m

def mixedRate (U : Piece (n+1)) := fraction (E U) (a U) (m U) (𝕀 U)

local notation "𝕓" => mixedRate C L en m a

def changeAt (U : Piece (n+1)) :=
  gain (E U) (m U) (a U) - gain (E U) (target (E U) (a U) (m U)) (a U)
    - (gamma:ℝ)/2*(𝕀 U-m U)

theorem enlarged_lo (ok : FinalCredit C L m en) {U} (hU : U ∈ L.removals) :
    m U ≤ 𝕀 U := by
  obtain ⟨_,hs,hr,_⟩ := ok U hU
  rw [enlarged]
  split
  · refine le_min ?_ hs
    rcases hr with h|h|h
    · rw [h]; norm_num
    · exact h.2
    exact h.2.trans (by norm_num)
  exact le_rfl

theorem enlarged_pos {U} (h : 0 < 𝕀 U) : 0 < m U := by
  rw [enlarged] at h
  split at h
  next h' => exact h'.1
  exact h

theorem enlarged_ok (ok : FinalCredit C L m en) : FinalCredit C L 𝕀 en := by
  intro U hU
  have lo := enlarged_lo C L en m ok hU
  obtain ⟨hm,hs,hr,h₀⟩ := ok U hU
  refine ⟨hm.trans lo,?_⟩
  rw [enlarged]
  split
  next h =>
    exact ⟨min_le_right _ _,.inr (.inl ⟨h.2.trans (by norm_num [y]),min_le_left _ _⟩),
      fun h' => (h.1.ne' (h₀ h')).elim⟩
  exact ⟨hs,hr,h₀⟩

theorem enlarged_income {U} (h : 0 < 𝕀 U) (he : E U ≤ 0.24)
    {u : ℝ} (hu : u ≤ 1/2) (hi : 2*u+E U ≤ support C L 𝕣 en U) :
    2*u+E U ≤ 𝕀 U := by
  rw [enlarged,ite_eq_left ⟨enlarged_pos C L en m h,he⟩]
  exact le_min (by linarith) hi

theorem mixed_ok (ok : FinalCredit C L m en)
    (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1) :
    ∀ U ∈ L.removals, 𝕓 U ∈ Set.Icc (0:ℝ) 1 := by
  intro U hU
  obtain ⟨hn,hh⟩ := ha U hU
  exact ⟨fraction_nonneg _ _ _ hn,(fraction_le _ hn (enlarged_lo C L en m ok hU)).trans hh⟩

theorem mixed_claim (ok : FinalCredit C L m en) {U} (hU : U ∈ L.removals) :
    claim x 𝕀 𝕓 U = gain (E U) (target (E U) (a U) (m U)) (a U) := by
  have eq := fraction_eq (E U) (a U) (enlarged_lo C L en m ok hU)
  unfold claim gain mixedRate
  split
  · rw [mul_assoc,mul_assoc]
    exact congrArg (fun z => (gamma:ℝ)/2*z) eq
  rfl

theorem mixed_endpoint (ok : FinalCredit C L m en)
    (stop : Piece (n+1) → Prop) {U} (hU : U ∈ L.removals) :
    retainedNet C L 𝕀 en stop U - claim x 𝕀 𝕓 U =
      retainedNet C L m en stop U - claim x m a U + changeAt C L en m a U := by
  have equiv : 0 < 𝕀 U ↔ 0 < m U :=
    ⟨enlarged_pos C L en m,fun hm => hm.trans_le (enlarged_lo C L en m ok hU)⟩
  have hs : surcharge (E U) (𝕀 U) = surcharge (E U) (m U) := by
    simp only [surcharge,equiv]
  rw [mixed_claim C L en m a ok hU,retainedNet,retainedNet,hs,changeAt,claim]
  by_cases hr : 𝕣 ∈ U
  · have h₀ := (ok U hU).2.2.2 hr
    have h₁ := (enlarged_ok C L en m ok U hU).2.2.2 hr
    rw [ite_eq_left hr,ite_eq_left hr,h₀,h₁]
    ring
  rw [ite_eq_right hr,ite_eq_right hr]
  ring

theorem change_nonpos (ok : FinalCredit C L m en) {U} (hU : U ∈ L.removals)
    (h : target (E U) (a U) (m U) = m U) : changeAt C L en m a U ≤ 0 := by
  rw [changeAt,h,sub_self,zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg gamma_nn zero_le_two)
    (sub_nonneg.mpr (enlarged_lo C L en m ok hU)))

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.mixed_endpoint
