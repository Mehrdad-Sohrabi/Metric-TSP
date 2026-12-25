import Reservations.ProposalNextGross
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Returning the savings globally on the activation ledger -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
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



variable (en stop : Piece (n+1) → Prop)
local notation "ℤ" => routed hn C L hc hK (T:=T) 𝕣 en

variable (a : Piece (n+1) → ℝ)
theorem gross_sum_delta (ok : FinalCredit C L m en)
    (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1) :
    (∑ P : d.Region, P.price * Δ P) + (∑ P : d.Region, P.price * savings L P) ≤
    (∑ P : d.Region, P.price * rateAt L P.P) +
    (∑ U ∈ members c ∩ L.removals, birth hc d.u U * activeDebit hn C L hc hK (T:=T) m en a U) +
    (∑ P : d.Region, P.price * (gross_freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P)) := by
  let f (U : Piece (n+1)) := if U ∈ L.removals then activeDebit hn C L hc hK (T:=T) m en a U else 0
  have hu : univ ∉ L.removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ (L.removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ L.removals, birth hc d.u U * activeDebit hn C L hc hK (T:=T) m en a U) =
      ∑ P : d.Region, P.price * f P.P := by
    rw [← sum_birth hc d f (by simp [f,hu]),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]

  rw [hb,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  by_cases hs : P.P ∈ L.removals
  · simp only [rateAt, gross_freeDebt, f,hs,or_true,ite_true,zero_add]
    exact gross_paid_activation hn C L hc hK m en a P ok ha hs
  simp only [f,hs,activeDebt,false_and,ite_false,add_zero]
  exact gross_charged hn C L hc hK P hs

end Reservations.Laminar.HeadSite.Access
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en stop : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

def gross_perRegion (P : (𝔇).Region) :=
  gross_freeDebt 𝕟 C 𝕃 hc ht (T := K₀) P + activeDebt 𝕟 C 𝕃 hc ht (T := K₀) m en a P

def grossBalance (β : ℝ) :=
    (∑ P : (𝔇).Region, P.price * gross_perRegion hc hx C ht en m a P) -
      (poleCost:ℝ)*(3/2-β+precision)

def grossSavings :=
    ∑ P : (𝔇).Region, P.price * HeadT1.savings 𝕃 P

private theorem combine_prices {δ s r b a f p q g z c t : ℝ}
    (h₁ : δ+s ≤ r+b+a) (h₂ : b+f ≤ p)
    (h₃ : q+g ≤ δ-z+f-c+t) (h₄ : r ≤ z+g) :
    q+s ≤ a-c+p+t := by
  linarith only [h₁,h₂,h₃,h₄]

theorem gross_active_price (ok : FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) +
      grossSavings (c:=c) (s:=s) (hs:=hs) hx ≤
      grossBalance hc hx C ht en m a β +
        (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + (R:ℝ)*(𝕃).art := by
  have h₁ := gross_sum_delta 𝕟 C 𝕃 hc ht (T := K₀) m en a ok ha
  have h₂ := sum_le_sum (s := members c ∩ (𝕃).removals)
    fun _ hU => activated_transfer 𝕟 C 𝕃 hc ht (T:=K₀) m en stop a ok hU
  conv_rhs at h₂ => rw [sum_add_distrib,← mul_sum,neutral,mul_zero,add_zero]
  rw [sum_add_distrib] at h₂
  have h₃ := activation_price hc hx C ht en stop m a ok ha β
  have h₄ := rate_sum (s:=s) (hs:=hs) hc hx
  unfold activatedBalance activatedChange at h₃
  unfold grossBalance grossSavings gross_perRegion
  exact combine_prices h₁ h₂ h₃ h₄

theorem gross_local_balance (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    {S : Finset (𝔇).Region} {U V I : (𝔇).Region → Piece (n+1)}
    (list : RegionList S U V I 𝕣) (μ : TreeDist n (internal x)) (J : (𝔇).Region → ℝ)
    (ons : ∀ P ∈ S, gross_perRegion hc hx C ht en m a P ≤
      (K:ℝ)*headCoeff * score hx μ S U V I P + J P)
    (off : ∀ P ∉ S, gross_perRegion hc hx C ht en m a P ≤ J P) :
    grossBalance hc hx C ht en m a (tourOpt c) ≤
      (∑ P : (𝔇).Region, P.price * J P) - (poleCost:ℝ)*precision := by
  have hp : (poleCost:ℝ) = 3 * ((K:ℝ)*headCoeff) := by
    unfold poleCost headCoeff
    push_cast
    ring
  have hK : 0 ≤ (K:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ K by decide +kernel)
  have h₁ := mul_le_mul_of_nonneg_left (list.limit hx μ hn2 hc unit) (mul_nonneg hK head_nn)
  have h₂ : (∑ P : (𝔇).Region, P.price * gross_perRegion hc hx C ht en m a P) ≤
      (K:ℝ)*headCoeff * (∑ P ∈ S, P.price * score hx μ S U V I P) +
      (∑ P : (𝔇).Region, P.price * J P) := by
    have he : univ.filter (· ∈ S) = S := by ext; simp
    rw [mul_sum]
    conv_rhs =>
      lhs
      arg 1
      rw [← he]
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    have hpos := ((𝔇).positive P.level).le
    by_cases h : P ∈ S
    · rw [ite_eq_left h, mul_left_comm ((K:ℝ)*headCoeff), ← mul_add]
      exact mul_le_mul_of_nonneg_left (ons P h) hpos
    rw [ite_eq_right h,zero_add]
    exact mul_le_mul_of_nonneg_left (off P h) hpos
  rw [grossBalance,hp]
  linarith only [h₁,h₂]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_active_price
#print axioms Reservations.Review.Initial.Access.gross_local_balance
