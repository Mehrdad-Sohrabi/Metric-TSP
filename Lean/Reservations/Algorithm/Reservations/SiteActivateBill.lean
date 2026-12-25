import Reservations.SiteActivateSkip
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The exact local activation ledger
A fraction in [0,1] may be chosen separately for every removed
member. Its price is transferred at the arrival rate, with the
remaining score term still at the formation rate.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access
open Laminar.HeadSite (everyEdge siteWeights site_secondCost siteDelta activeGift neutral)
set_option maxHeartbeats 4700000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝔼" => everyEdge (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C 𝕃 hc ht (T := K₀) 𝕣
local notation "𝔻" => site_secondCost 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
variable (en stop : Piece (n+1) → Prop)
local notation "𝕏" => retainedNeed 𝕟 C 𝕃 hc ht (T := K₀) 𝕣 en stop

variable (m a : Piece (n+1) → ℝ)
def activatedChange (U : Piece (n+1)) :=
  (gamma:ℝ) * retainedOpening 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en stop U +
    (rho:ℝ)*(skipped hc (𝔇).u U)*((gamma:ℝ)*(routed 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en U - m U/2) -
      claim x m a U)
def activatedBalance (β : ℝ) :=
  (∑ P : (𝔇).Region, P.price * siteDelta 𝕟 C 𝕃 hc ht (T := K₀) P) -
  (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) +
  (∑ U ∈ members c ∩ (𝕃).removals, activatedChange hc hx C ht en stop m a U) -
  (poleCost:ℝ)*(3/2-β+precision)

theorem activation_price (ok : FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 ≤
      activatedBalance hc hx C ht en stop m a β + (R:ℝ)*(𝕃).art := by
  have h₀ := saved_account (s := s) (hs := hs) hc hx 𝕏 β
  have h := activation_payment 𝕟 C 𝕃 hc ht (T := K₀) en m a ok ha
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, activeReturn 𝕟 C 𝕃 hc ht (T:=K₀) en m a U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold retainedCharge activatedBalance
  unfold retainedNeed at h₀ ⊢
  rw [site_delta_sum]
  simp only [activatedChange,activeReturn,sum_add_distrib,← mul_sum] at h h₀ ⊢
  linarith only [h,h₀]

end Reservations.Review.Initial.Access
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

def activeDebit (U : Piece (n+1)) :=
  routedDebit hn C L hc hK (T:=T) m en U - (mu:ℝ)*claim x m a U

theorem activated_transfer (ok : FinalCredit C L m en) {U : Piece (n+1)}
    (hU : U ∈ members c ∩ L.removals) :
    birth hc d.u U * activeDebit hn C L hc hK (T:=T) m en a U +
      ((gamma:ℝ)*retainedOpening hn C L hc hK (T:=T) 𝕣 en stop U +
      (rho:ℝ)*skipped hc d.u U*((gamma:ℝ)*(ℤ U - m U/2)-claim x m a U)) ≤
      arrival hc d.u U * (retainedNet C L m en stop U - claim x m a U) +
      (gamma:ℝ)*(arrival hc d.u U * clearingOffset C L 𝕣 U) := by
  obtain ⟨hu,hm⟩ := mem_inter.mp hU
  obtain ⟨_,hb,hk,_⟩ := prices_nn hc (shift_ok d) hu
  have hb' : birth hc d.u U ≤ (chi:ℝ)*arrival hc d.u U :=
    (birth_price hc (shift_ok d) hu).trans_le (sub_le_self _ (mul_nonneg
    (show 0 ≤ 1-(chi:ℝ) by norm_num [chi,mu,rho]) hk))
  have heq : (mu:ℝ)*birth hc d.u U + (rho:ℝ)*skipped hc d.u U = arrival hc d.u U := by
    rw [birth_price hc (shift_ok d) hu]
    norm_num [chi,mu,rho]
    ring
  have heq' := congrArg (fun z => ((gamma:ℝ)*(ℤ U-m U/2)-claim x m a U)*z) heq
  have hs := mul_le_mul_of_nonneg_right hb' (surcharge_nn (Grid.excess x U) (m U))
  unfold activeDebit routedDebit retainedOpening retainedNet clearingOffset headCoeff
  by_cases hr : 𝕣 ∈ U
  · have h0 : live C L 𝕣 U = 0 := ite_eq_left hr
    have hm' : m U = 0 := (ok U hm).2.2.2 hr
    simp only [afterField,unspent,muted,hr,not_true_eq_false,false_and,and_false,↓reduceIte,h0,hm'] at heq' hs ⊢
    linarith only [heq',hs]
  have hi := incident_eq C L 𝕣 hr
  rw [← hi]
  simp only [afterField,hr,↓reduceIte]
  linarith only [heq',hs]
theorem activation_sum_delta (ok : FinalCredit C L m en)
    (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1) :
    (∑ P : d.Region, P.price * Δ P) ≤
    (∑ P : d.Region, P.price * surviving hn C L hc hK (T := T) P) +
    (∑ U ∈ members c ∩ L.removals, birth hc d.u U * activeDebit hn C L hc hK (T:=T) m en a U) +
    (∑ P : d.Region, P.price * activeDebt hn C L hc hK (T:=T) m en a P) := by
  let f (U : Piece (n+1)) := if U ∈ L.removals then activeDebit hn C L hc hK (T:=T) m en a U else 0
  have hu : univ ∉ L.removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ (L.removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ L.removals, birth hc d.u U * activeDebit hn C L hc hK (T:=T) m en a U) =
      ∑ P : d.Region, P.price * f P.P := by
    rw [← sum_birth hc d f (by simp [f,hu]),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]
  rw [hb,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  unfold surviving f
  split
  · rename_i hs
    rw [zero_add]
    exact paid_activation hn C L hc hK m en a P ok ha hs
  rename_i hs
  simp [activeDebt,hs]

end Reservations.Laminar.HeadSite.Access
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access
open Laminar.HeadSite (everyEdge siteWeights site_secondCost siteDelta activeGift neutral)
set_option maxHeartbeats 4200000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

variable (en stop : Piece (n+1) → Prop)

variable (m a : Piece (n+1) → ℝ)

def activationBalance (β : ℝ) :=
  proposalBalance hc hx C ht β +
    ∑ P : (𝔇).Region, P.price * activeDebt 𝕟 C 𝕃 hc ht (T:=K₀) m en a P

theorem active_price (ok : FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) ≤
      activationBalance hc hx C ht en m a β +
        (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + (R:ℝ)*(𝕃).art := by
  have h₁ := activation_sum_delta 𝕟 C 𝕃 hc ht (T := K₀) m en a ok ha
  have h₂ := sum_le_sum (s := members c ∩ (𝕃).removals)
    fun _ hU => activated_transfer 𝕟 C 𝕃 hc ht (T:=K₀) m en stop a ok hU
  conv_rhs at h₂ => rw [sum_add_distrib,← mul_sum,neutral,mul_zero,add_zero]
  rw [sum_add_distrib] at h₂
  have h₃ := activation_price hc hx C ht en stop m a ok ha β
  have h₄ := survivor_paid hc hx C ht β
  unfold activatedBalance activatedChange at h₃
  unfold survivingBalance at h₄
  unfold activationBalance
  linarith only [h₁,h₂,h₃,h₄]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.active_price
