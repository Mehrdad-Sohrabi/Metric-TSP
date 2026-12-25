import Reservations.ProposalChart
import Reservations.ProposalTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Remaining positive charges in the actual §8 forest budget
A small surviving deficit requires a wall test or a witness violating
one of the actual 76 rows. Activated deficits face both factor tests.
Larger deficits require the middle or high parent argument.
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




def RowFailure (e : ℝ) : Prop :=
  ∃ r q : ℚ, (r,q) ∈ headData ∧ e ≤ (r:ℝ) ∧ ∃ u T : ℝ,
    0 ≤ e ∧ e < u ∧ u ≤ 1/2 ∧ 0 ≤ T ∧ T < u-e ∧
    (q:ℝ) * min (Small.factorI e u T) (Small.factorY e u T) < 1

theorem surviving_failure {e : ℝ} (he : e < 0.093)
    (hh : ChartFailure e (benchmark e)) : RowFailure e := by
  obtain ⟨u,T,t,l,hn,_,hu,hu',hT,hT',_,_,_,_,h,_⟩ := hh
  obtain ⟨r,q,hr,hq,hq',hb⟩ := benchmark_row hn he
  refine ⟨r,q,hr,hq,u,T,hn,hu,hu',hT,hT',?_⟩
  have hl := (lt_div_iff₀ hq').mp (h.trans_le hb)
  have hK : 0 < (K:ℝ) := by norm_num [K]
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [hl]

def Pressure : Prop :=
  ((E ≤ (y:ℝ)) ∧ ((D).large.card = 2 ∨ (D).large.card = 3) ∧
    (Overloaded hc hx C ht en P ∨ PairWall hc hx C ht en P ∨
      (P.P ∈ (𝕃).removals ∧ E ≤ 0.24 ∧ ChartFailure E (a P.P)) ∨
      (P.P ∉ (𝕃).removals ∧ E < 0.093 ∧ RowFailure E))) ∨
  ((y:ℝ) < E ∧ P.P ∉ (𝕃).removals ∧
    (E < 0.4 ∨ (E < 2 ∧ ((𝕃).localPlan P).outside < Child.localRebate E ∧
      ∀ v ∈ (D).rem, ((𝕃).localPlan P).outside + (D).b v < Child.localRebate E)))

theorem pressure (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (hr : 𝕣 ∉ P.P) : Pressure hc hx C ht en a P := by
  rcases le_or_gt E (y:ℝ) with he|he
  · obtain ⟨hc',hs⟩ := force_small hc hx C ht en m a P ha h hr he
    refine .inl ⟨he,hc',?_⟩
    by_cases on : P ∈ (𝔹).regions
    · have hh := selected_failure hc hx C ht en m a P ha h on
      obtain ⟨hu,hf⟩ := hs ((automatic hc hx C ht en m a ha).splits P on)
      refine .inr (.inr ?_)
      by_cases hm : P.P ∈ (𝕃).removals
      · rw [Laminar.HeadSite.Access.multiplier,ite_eq_left hm] at hh
        exact .inl ⟨hm,hu,hh⟩
      rw [Laminar.HeadSite.Access.multiplier,ite_eq_right hm] at hh
      exact .inr ⟨hm,hf.resolve_left hm,surviving_failure (hf.resolve_left hm) hh⟩
    rcases forced_retention hc hx C ht en m a P ha h hr he on with hi|hi
    · exact .inl hi
    exact .inr (.inl hi)
  refine .inr ⟨he,?_,?_⟩
  · intro hm
    have hh := (removed_positive hc hx C ht en m a P h hm).1
    exact he.not_ge (hh.trans (by norm_num [y]))
  rcases lt_or_ge E 0.4 with hu|hu
  · exact .inl hu
  exact .inr (force_high hc hx C ht en m a P h hu).2

variable (Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx))
    (inc : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
    (en' : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
    (pair : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
    (rx : RationalData x)

local notation "Ω" => extraEnabled 𝕃 en'
local notation "ζ" => Z.extraAt pair inc
local notation "φ₁" => rateMap (L:=𝕃) (bonusRate 𝕃 rx)
local notation "ℋ" => selectedList hc hx C ht (Ω) (ζ) (φ₁)

def extraLocal := residual hc hx C ht (Ω) (ζ) (φ₁) (ℋ) P

theorem extra_pressure (h : 0 < extraLocal hc hx C ht P Z inc en' pair rx) :
    𝕣 ∉ P.P ∧ (P.P ∈ (𝕃).removals → (3 + (Column.phi:ℝ))*E < ζ P.P) ∧
      Pressure hc hx C ht (Ω) (φ₁) P := by
  have hx' := removed_positive hc hx C ht (Ω) (ζ) (φ₁) P h
  have hr : 𝕣 ∉ P.P := by
    by_cases hm : P.P ∈ (𝕃).removals
    · intro h'
      have hp := (hx' hm).2.2
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
      rw [SiteRequests.extraAt_eq _ _ _ i hi,SiteRequests.extraIncoming,ite_eq_left h'] at hp
      exact lt_irrefl _ hp
    exact (free_positive hc hx C ht (Ω) (ζ) (φ₁) P h hm).1
  have valid : rateAllowed (L:=𝕃) (bonusRate 𝕃 rx) := fun i {U} _ => bonusRate_range 𝕃 rx i U
  exact ⟨hr,fun hm => (hx' hm).2.1,pressure hc hx C ht (Ω) (ζ) (φ₁) P
    (fun U hm => (rate_allowed _ valid U hm).1) h hr⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.extra_pressure
