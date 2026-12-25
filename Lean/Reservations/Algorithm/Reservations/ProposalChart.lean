import Reservations.ProposalWalls
import Reservations.ProposalThreshold
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Localized obstruction for automatically selected low deficits
The same physical parameters have to fail both inequalities.
The assigned comparison retains the exact excluded mass.
-/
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



def ChartFailure (e b : ℝ) : Prop :=
  ∃ u T t l : ℝ, 0 ≤ e ∧ e ≤ 0.24 ∧ e < u ∧ u ≤ 1/2 ∧
    0 ≤ T ∧ T < u-e ∧ 0 < t ∧ t ≤ u-T-e ∧ 0 ≤ l ∧ l ≤ 1.5*e ∧
    (K:ℝ)*min (Small.factorI e u T) (Small.factorY e u T) < b ∧
    (K:ℝ)*min (Small.fullI e u T (Small.correction e)) (Small.fullY e u T)*t <
      b*t+(K:ℝ)*Real.exp (-1)*l

theorem selected_failure (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (on : P ∈ (𝔹).regions) :
    ChartFailure E (multiplier (P.P ∈ (𝕃).removals) E (a P.P)) := by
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
  have hm : l ≤ 1.5*E := by
    have g : Small.Cell x 𝕣 P.P ((𝔹).inner P) U V :=
      ⟨hr,H.list.witness P on,eq.le.trans he,(P.mem_children.mp (P.kid_mem v)).2,
        (P.mem_children.mp (P.kid_mem w)).2,(P.mem_children.mp (P.kid_mem v)).1.nonempty,
        (P.mem_children.mp (P.kid_mem w)).1.nonempty,HeadTripod.child_separation P v w hne⟩
    have hi := g.witness
    rw [eq] at hi
    exact (H.leak P on).trans (by linarith only [hi,g.j0 hx])
  rw [residual,ite_eq_left on] at h
  refine ⟨u,r,t,l,hn,he,by linarith only [hn',hp,ht'],hu,hn',
    by linarith only [hp,ht'],hp,ht',hl,hm,?_⟩
  exact chart_tests hn he (ha P.P) hp (by linarith only [ht',hu,hn']) (lt_min_iff.mp h).2

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.selected_failure
