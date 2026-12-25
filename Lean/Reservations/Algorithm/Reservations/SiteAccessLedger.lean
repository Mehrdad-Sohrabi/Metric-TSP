import Reservations.SiteAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Accounting for omitted directions before choosing the assignments
Interior directions are charged only from activated sources. If a removed
member is stopped, every direction leaving that member is deleted.
The restoration price then vanishes at that member.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C

variable (en stop : Piece n → Prop)
def muted (U : Piece n) := U ∈ L.removals ∧ root ∉ U ∧ stop U ∧ ¬en U

def unspent (U : Piece n) :=
  if muted L root en stop U then 0 else outbound C L U

def uncharged (U : Piece n) :=
  if muted L root en stop U then 0 else restore (Grid.excess x U)

def afterField (U : Piece n) :=
  if root ∈ U then 2 * inbound C U - 4 else uncharged L root en stop U

def retainedOpening (U : Piece n) :=
  arrival hc d.u U * (afterField C L root en stop U + live C L root U - inbound C U -
    (routed hn C L hc hK (T:=T) root en U + unspent C L root en stop U))

def retainedNeed : ℝ :=
  2 * chargeTotal hc d.u (roots c root) + reachedLoss hn C 𝔼 hc hK (T:=T) W root +
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
    ∑ U ∈ members c ∩ L.removals, retainedOpening hn C L hc hK (T:=T) root en stop U

end Reservations.Laminar.HeadSite.Access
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

def retainedCharge (β : ℝ) : ℝ :=
  siteHeadCharge (s := s) (hs := hs) hc hx ((𝕃).mixedScore 𝕄) 𝕏 β

def retainedChange (U : Piece (n+1)) :=
  (gamma:ℝ) * retainedOpening 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en stop U +
    (gamma:ℝ)*rho*(skipped hc (𝔇).u U)*(routed 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en U/2)

def retainedBalance (β : ℝ) :=
  (∑ P : (𝔇).Region, P.price * siteDelta 𝕟 C 𝕃 hc ht (T := K₀) P) -
  (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) +
  (∑ U ∈ members c ∩ (𝕃).removals, retainedChange hc hx C ht en stop U) -
  (poleCost:ℝ)*(3/2-β+precision)

theorem retained_price (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 ≤
      retainedBalance hc hx C ht en stop β + (R:ℝ)*(𝕃).art := by
  have h₀ := saved_account (s := s) (hs := hs) hc hx 𝕏 β
  have h := routed_payment 𝕟 C 𝕃 hc ht (T := K₀) 𝕣 en
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, routedReturn 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 en U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold retainedCharge retainedBalance
  unfold retainedNeed at h₀ ⊢
  rw [site_delta_sum]
  simp only [retainedChange,routedReturn,sum_add_distrib,← mul_sum] at h h₀ ⊢
  linarith only [h,h₀]

end Reservations.Review.Initial.Access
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
def FinalCredit : Prop :=
  ∀ U ∈ L.removals, 0 ≤ m U ∧ m U ≤ support C L 𝕣 en U ∧
    (m U = 0 ∨ ordinaryRange (Grid.excess x U) (m U)) ∧ (𝕣 ∈ U → m U = 0)

def routedDebit (U : Piece (n+1)) :=
  headCoeff*(ℤ U-m U/2)+surcharge (Grid.excess x U) (m U)

def retainedNet (U : Piece (n+1)) :=
  (gamma:ℝ)*(if 𝕣 ∈ U then -4 else uncharged L 𝕣 en stop U - unspent C L 𝕣 en stop U - m U/2) +
    (chi:ℝ)*surcharge (Grid.excess x U) (m U)

theorem retained_transfer (ok : FinalCredit C L m en) {U : Piece (n+1)}
    (hU : U ∈ members c ∩ L.removals) :
    birth hc d.u U * routedDebit hn C L hc hK (T:=T) m en U +
      ((gamma:ℝ)*retainedOpening hn C L hc hK (T:=T) 𝕣 en stop U +
      (gamma:ℝ)*rho*skipped hc d.u U*(ℤ U/2)) ≤
      arrival hc d.u U * retainedNet C L m en stop U +
      (gamma:ℝ)*(arrival hc d.u U * clearingOffset C L 𝕣 U) := by
  obtain ⟨hu,hm⟩ := mem_inter.mp hU
  obtain ⟨_,hb,hk,_⟩ := prices_nn hc (shift_ok d) hu
  have hs : m U ≤ ℤ U := by
    by_cases hr : 𝕣 ∈ U
    · rw [(ok U hm).2.2.2 hr]; exact routed_nn hn C L hc hK 𝕣 en U
    exact (ok U hm).2.1.trans (routed_floor hn C L hc hK 𝕣 en U hr)
  have h := arrival_transfer (e := Grid.excess x U)
    (r := afterField C L 𝕣 en stop U + live C L 𝕣 U - inbound C U)
    (w := unspent C L 𝕣 en stop U) hb hk (routed_nn hn C L hc hK (T:=T) 𝕣 en U) hs
    (birth_price hc (shift_ok d) hu)
  unfold routedDebit retainedOpening retainedNet clearingOffset
  by_cases hr : 𝕣 ∈ U
  · have h0 : live C L 𝕣 U = 0 := ite_eq_left hr
    have hm' : m U = 0 := (ok U hm).2.2.2 hr
    simp only [afterField,unspent,muted,hr,not_true_eq_false,false_and,and_false,↓reduceIte,h0,hm'] at h ⊢
    linarith only [h]
  have hi := incident_eq C L 𝕣 hr
  rw [← hi] at h ⊢
  simp only [afterField,hr,↓reduceIte] at h ⊢
  linarith only [h]
theorem routed_delta (ok : FinalCredit C L m en) (P : d.Region) (ha : P.P ∈ L.removals) :
    Δ P ≤ routedDebit hn C L hc hK (T:=T) m en P.P := by
  obtain ⟨hm,hm',he,hr0⟩ := ok P.P ha
  have hs : 0 ≤ savings L P := sum_nonneg fun U _ => saved_nn (P.outer_nn hx U) _
  by_cases hr : 𝕣 ∈ P.P
  · exact (root_delta hn C L hc hK P hr).trans (add_nonneg
      (mul_nonneg head_nn (by rw [hr0 hr,zero_div,sub_zero];exact routed_nn hn C L hc hK 𝕣 en _)) (surcharge_nn _ _))
  rcases hm.eq_or_lt with h|h
  · rw [routedDebit,← h,surcharge,ite_eq_right (lt_irrefl _),zero_div,sub_zero,add_zero]
    exact (routed_full hn C L hc hK en P ha).trans (sub_le_self _ hs)
  have hg := he.resolve_left h.ne'
  unfold routedDebit
  rw [surcharge,ite_eq_left h]
  refine (routed_half hn C L hc hK en P hr ha hm' hg).trans ?_
  exact (sub_le_self _ hs).trans (add_le_add le_rfl (le_max_right _ _))

theorem routed_sum_delta (ok : FinalCredit C L m en) :
    (∑ P : d.Region, P.price * Δ P) ≤
    (∑ P : d.Region, P.price * surviving hn C L hc hK (T := T) P) +
    (∑ U ∈ members c ∩ L.removals, birth hc d.u U * routedDebit hn C L hc hK (T:=T) m en U) := by
  let f (U : Piece (n+1)) := if U ∈ L.removals then routedDebit hn C L hc hK (T:=T) m en U else 0
  have hu : univ ∉ L.removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ (L.removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ L.removals, birth hc d.u U * routedDebit hn C L hc hK (T:=T) m en U) =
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
    exact routed_delta hn C L hc hK m en ok P ha
  rw [add_zero]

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
theorem retained_surviving {m : Piece (n+1) → ℝ} (ok : FinalCredit C 𝕃 m en) (β : ℝ) :
    retainedBalance hc hx C ht en stop β ≤ survivingBalance hc hx C ht β +
      (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * retainedNet C 𝕃 m en stop U) := by
  have h₁ := routed_sum_delta 𝕟 C 𝕃 hc ht (T := K₀) m en ok
  have h₂ := sum_le_sum (s := members c ∩ (𝕃).removals)
    fun _ hU => retained_transfer 𝕟 C 𝕃 hc ht (T:=K₀) m en stop ok hU
  conv_rhs at h₂ => rw [sum_add_distrib,← mul_sum,neutral,mul_zero,add_zero]
  rw [sum_add_distrib] at h₂
  unfold retainedBalance survivingBalance retainedChange
  linarith only [h₁,h₂]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.retained_surviving
#print axioms Reservations.Review.Initial.Access.retained_price
