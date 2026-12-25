import Reservations.ProposalTodayIncoming
import Reservations.ProposalTodaySurviving
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Measured quantities of an active selected region and its two poles -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4100000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕄" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "δ" => perRegion hc hx C ht en m a


local notation "𝔹" => selectedList hc hx C ht en m a
local notation "𝕁" => residual hc hx C ht en m a (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "D" => 𝕄 P
local notation "G" => edgeGraph (C.tree P)



def lossAt := pairSum x P.P ((𝔹).inner P \ (𝔹).parent P)

theorem paid_geometry (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (hm : P.P ∈ (𝕃).removals)
    (h : 0 < 𝕁 P) (on : P ∈ (𝔹).regions) :
    ∃ u r t : ℝ,
      Small.Survivor.obstruction E u r (a P.P) ∧ 0 < t ∧
      0 ≤ lossAt hc hx C ht en m a P ∧
      2*u+E ≤ Laminar.HeadSite.Access.support C 𝕃 𝕣 en P.P ∧
      𝕁 P ≤ headCoeff * max 0 (a P.P * (Child.distribution E*t) -
          (K:ℝ)*Small.Survivor.guaranteed E u r (lossAt hc hx C ht en m a P) t) := by
  have H := automatic hc hx C ht en m a ha
  have he := H.small P on
  have hr := H.list.free P on
  have eq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    rfl
  let v := (𝔹).left P
  let w := (𝔹).right P
  let U := P.kid v
  let V := P.kid w
  let u := width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (D).live v w
  let r := Small.reserve x P.P U V
  let t := Small.uncovered x P.P U V u
  let l := pairSum x P.P ((𝔹).inner P \ (𝔹).parent P)
  have hn := parent_excess_nn P hx
  have hne : v ≠ w := fun h => (H.list.poles P on).2.2 (congrArg P.kid h)
  obtain ⟨hu,hp,_⟩ := measured_pair 𝕟 C 𝕃 hc ht (T:=K₀) en m a P hr he ha
    (H.active P on) (H.splits P on) hne (H.large P on)
  change u ≤ 1/2 at hu
  change 0 < t at hp
  have hn' : 0 ≤ r := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hfees : 0 ≤ Small.fees x P.P U V := by
    have h₀ := actual_target 𝕟 C 𝕃 hc ht (T:=K₀) en P hr v w
    have h₁ : (D).topDef v + (D).topDef w = Small.reserve x P.P U V := by
      unfold actual
      split <;> rfl
    rw [HeadTripod.Cell.target,h₁] at h₀
    rw [← add_left_cancel h₀]
    exact add_nonneg (HeadTripod.poleFee_nn P hx v) (HeadTripod.poleFee_nn P hx w)
  have ht' : t ≤ u-r-E := by
    show u - (r + Small.fees x P.P U V) - ex x P.P ≤ u-r-E
    rw [eq]
    linarith only [hfees]
  have hl : 0 ≤ l := by
    have hl' := Admissible.pair_mono hx P.P (empty_subset ((𝔹).inner P \ (𝔹).parent P))
    simpa only [l,pairSum,sum_empty,sum_const_zero] using hl'
  have income : 2*u+E ≤ Laminar.HeadSite.Access.support C 𝕃 𝕣 en P.P := by
    have bound : (∑ i ∈ (D).live, (D).mass i) ≤
        Laminar.HeadSite.Access.support C 𝕃 𝕣 en P.P := by
      rw [actual,ite_eq_left hm]
      exact Laminar.HeadSite.Access.restricted_mass 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en P hm
    have eu : u = (D).lesser v w - E/2 :=
      actual_width 𝕟 C 𝕃 hc ht (T:=K₀) en P hr v w
    rw [eu]
    refine (D).width_income hne ?_ bound
    rw [H.large P on]
    ext i
    simp [v,w]
  have hnum : 𝕁 P ≤ headCoeff * numeric (P.P ∈ (𝕃).removals) E (a P.P) u r l t := by
    rw [residual,ite_eq_left on]
    exact min_le_right _ _
  have tests := chart_tests hn he (ha P.P) hp (by linarith only [ht',hu,hn'])
    (h.trans_le hnum)
  rw [Laminar.HeadSite.Access.multiplier,ite_eq_left hm] at tests
  have fail : Small.Survivor.obstruction E u r (a P.P) :=
    ⟨hn,he,by linarith only [hn',hp,ht'],hu,hn',by linarith only [hp,ht'],tests.1⟩
  rw [numeric,Laminar.HeadSite.Access.charge,ite_eq_left hm,payment_equiv] at hnum
  exact ⟨u,r,t,fail,hp,hl,income,hnum⟩

theorem selected_removed (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (on : P ∈ (𝔹).regions) : P.P ∈ (𝕃).removals := by
  by_contra hm
  have H := automatic hc hx C ht en m a ha
  have he := (H.small P on).trans (by norm_num [y] : (0.24:ℝ) ≤ (y:ℝ))
  have hs := force_small hc hx C ht en m a P ha h (H.list.free P on) he
  have hh := selected_failure hc hx C ht en m a P ha h on
  rw [Laminar.HeadSite.Access.multiplier,ite_eq_right hm] at hh
  exact no_surviving_chart (((hs.2 (H.splits P on)).2).resolve_left hm) hh

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.paid_geometry
#print axioms Reservations.Review.Initial.Access.selected_removed
