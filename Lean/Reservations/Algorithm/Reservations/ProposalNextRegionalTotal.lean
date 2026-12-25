import Reservations.ProposalNextRegional
import Reservations.ProposalNextNarrowEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Isolating exactly the regional term on the high support

The transfer is valid for any one entropy-limit law. It bounds the
regional part using the ordinary and last child increment at actual
conditional marginal weights. RegionalCreditRows carries this term into the global comparison.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5200000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
open Reservations.Exterior.Controls.Region (Stage)
local notation "𝕊" => Bands.rootFree P.P
local notation "Ɑ" => jointOpenBill hc hx C ht en m a
local notation "𝕎" => testedWall 𝕟 C 𝕃 hc ht (T:=K₀)
local notation "𝕌" => Finset.filter (narrowSupport hc hx C ht en) univ

theorem conditioned_with_change (hl : 0.4 ≤ E) (off : ¬overloadedWall 𝕟 C 𝕃 hc ht (T:=K₀) P) (hp : 0 < Ɑ P)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (stage : Stage) (nm : stage ≠ .combined) :
    eligibleRegion P ∧ ∃ h : 0 < ν.probEvent (InducesTreeOn 𝕊),
      Ɑ P ≤ regionalIncrement 𝕃 P ν h stage + HeadT1.priceChange 𝕃 (HeadT1.bestSplit 𝕃) P := by
  have hn := sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
  have hb := mul_nonneg (show 0 ≤ (mu:ℝ) by norm_num [mu,rho]) (childReturn_nn 𝕃 P.P)
  have h := hb.trans_lt hn
  rw [gross_openBill] at h hn
  by_cases on : P ∈ (𝔹).regions
  · rw [ite_eq_left on] at h
    exact (lt_irrefl _ h).elim
  rw [ite_eq_right on] at h hn
  have hs : P.P ∉ (𝕃).removals := by
    intro hm
    have hh := (gross_removed_positive hc hx C ht en (𝕀) (𝕓) P h hm).1
    linarith only [hh,hl]
  have hr := (gross_free_positive hc hx C ht en (𝕀) (𝕓) P h hs).1
  have hcap := gross_residual_le hc hx C ht en (𝕀) (𝕓) (𝔹) P
  rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hs h.1),
    add_zero,gross_freeDebt,ite_eq_right (not_or_intro hr hs)] at hcap
  have due : stillOwes 𝕟 C 𝕃 hc ht (T:=K₀) P := hn.trans_le hcap
  have he := (high_after_return 𝕟 C 𝕃 hc ht P hr hs hl due).1
  obtain ⟨hh,paid⟩ := high_regional_with_change 𝕟 C 𝕃 hc ht P hr hs hl due off ν hν stage nm
  refine ⟨⟨hr,he⟩,hh,?_⟩
  rw [jointOpenBill,gross_openBill,ite_eq_right on,max_eq_right (sub_nonneg.mpr hn.le)]
  exact (sub_le_sub hcap le_rfl).trans paid

theorem conditioned_open (hl : 0.4 ≤ E) (off : ¬ 𝕎 P) (hp : 0 < Ɑ P)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (stage : Stage) (nm : stage ≠ .combined) :
    E < 2 ∧ ∃ h : 0 < ν.probEvent (InducesTreeOn 𝕊),
      Ɑ P ≤ regionalIncrement 𝕃 P ν h stage := by
  obtain ⟨h,hd,paid⟩ := conditioned_with_change hc hx C ht en m a P hl (fun hw => off hw.1) hp ν hν stage nm
  exact ⟨h.2,hd,paid.trans (add_le_of_nonpos_right (HeadT1.best_nonpos 𝕃 P))⟩

def regionalPart :=
  0.4 ≤ E ∧ ¬ 𝕎 P ∧ 0 < Ɑ P

def unpricedTotal :=
  (∑ P ∈ (𝕌).filter (fun Q => Grid.excess x Q.P < 0.4 ∨ 𝕎 Q), P.price * Ɑ P) -
    (poleCost:ℝ)*precision

def actualIncrement (ν : TreeDist n (internal x)) :=
  if h : 0 < ν.probEvent (InducesTreeOn 𝕊) then
    regionalIncrement 𝕃 P ν h (if E ≤ 1 then .ordinary else .last)
  else 0

def incrementTotal (ν : TreeDist n (internal x)) :=
  ∑ P ∈ (𝕌).filter (regionalPart hc hx C ht en m a),
    P.price * actualIncrement hx P ν

theorem narrow_regional (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) :
    narrowTotal hc hx C ht en m a ≤
      unpricedTotal hc hx C ht en m a + incrementTotal hc hx C ht en m a ν := by
  rw [narrowTotal,unpricedTotal,incrementTotal,sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  conv_rhs => lhs; rw [sum_filter]
  conv_rhs => rhs; rw [sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun Q _ => ?_
  by_cases h : Grid.excess x Q.P < 0.4 ∨ 𝕎 Q
  · have hh : ¬regionalPart hc hx C ht en m a Q :=
      fun hh => h.elim (fun hx => hx.not_ge hh.1) hh.2.1
    rw [ite_eq_left h,ite_eq_right hh,add_zero]
  rw [ite_eq_right h,zero_add]
  obtain ⟨he,ho⟩ := not_or.mp h
  have hl := le_of_not_gt he
  by_cases hp : 0 < Ɑ Q
  · have hs : regionalPart hc hx C ht en m a Q := ⟨hl,ho,hp⟩
    rw [ite_eq_left hs,actualIncrement]
    let r : Stage := if Grid.excess x Q.P ≤ 1 then .ordinary else .last
    have nr : r ≠ .combined := by unfold r; split <;> simp
    obtain ⟨_,hd,price⟩ := conditioned_open hc hx C ht en m a Q hl ho hp ν hν r nr
    rw [dite_eq_left hd]
    exact mul_le_mul_of_nonneg_left price ((𝔇).positive Q.level).le
  have hh : ¬regionalPart hc hx C ht en m a Q := fun hh => hp hh.2.2
  rw [ite_eq_right hh]
  exact mul_nonpos_of_nonneg_of_nonpos ((𝔇).positive Q.level).le (le_of_not_gt hp)

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.conditioned_open
#print axioms Reservations.Review.Initial.Access.narrow_regional
