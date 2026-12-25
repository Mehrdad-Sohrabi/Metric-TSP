import Reservations.SiteActivateBill
import Reservations.SiteAccessValue
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Arrival credits at placed contacts with activation
On a cleared mate contact the root allowance pays the shortfall
from losing the entire directed mass, including its activation.
The transfer is internal to one site and sums to zero.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 4200000
set_option maxRecDepth 5900
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} {C : ChildTrees d} (rx : RationalData x)
  (r : Fin L.m → Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "𝕘" => activated L rx
local notation "𝕡" => pairPortion L rx
local notation "𝕖" => enabled L rx

def rateMap (U : Piece (n+1)) :=
  ∑ i, if U ∈ (L.step i).ends then r i U else 0

theorem rateMap_eq (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    rateMap (L:=L) r U = r i U := by
  rw [rateMap,sum_eq_single_of_mem i (mem_univ _),ite_eq_left hu]
  exact fun j _ hj => ite_eq_right fun h => hj (L.no_repeat h hu)

def rateAllowed := ∀ i {U}, U ∈ (L.step i).ends → r i U ∈ Set.Icc (0:ℝ) 1

theorem rate_allowed (h : rateAllowed (L:=L) r) :
    ∀ U ∈ L.removals, rateMap (L:=L) r U ∈ Set.Icc (0:ℝ) 1 := by
  intro U hU
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hU
  rw [rateMap_eq r i hi]
  exact h i hi

def pairTax (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∈ largerEnd L i then
    2*((if U = largerEnd L i then 𝕡 i (L.U i) + 𝕡 i (L.V i) else 0) - 𝕡 i U) else 0

theorem pairTax_sum (i : Fin L.m) :
    pairTax (L:=L) rx i (L.U i) + pairTax (L:=L) rx i (L.V i) = 0 := by
  have hne : L.U i ≠ L.V i := (L.avail i).adj.ne
  unfold pairTax
  have he : largerEnd L i = L.U i ∨ largerEnd L i = L.V i :=
    (mem_insert.mp (largerEnd_spec L i).1).imp_right mem_singleton.mp
  rcases he with he|he <;> simp [he,hne,hne.symm] <;> split <;> ring

theorem pairTax_bound (i : Fin L.m) {U : Piece (n+1)} (_hu : U ∈ (L.step i).ends) :
    𝕡 i U + pairTax (L:=L) rx i U/2 ≤ 1 := by
  have h := pairPortion_split (L:=L) rx i
  have h1 := (pairPortion_bounds L rx i U).2
  have h2 := (pairPortion_bounds L rx i (smallerEnd L i)).2
  unfold pairTax
  split_ifs <;> linarith only [h,h1,h2]

theorem gain_half {e m a : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m) (ha : a ≤ 1) :
    gain e m a ≤ (gamma:ℝ)*m/2 := by
  have h : max 0 (m-3*e) ≤ m := max_le hm (by linarith only [he])
  linarith only [gain_le (m:=m) he ha,mul_le_mul_of_nonneg_left h HeadPole.gamma_nn]

theorem gain_step {e m l a : ℝ} (hl : 0 ≤ l) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    gain e (m+l) a ≤ gain e m a + (gamma:ℝ)*l/2 := by
  unfold gain
  split
  · have h : max 0 (m+l-(3+(Column.phi:ℝ))*e) ≤ max 0 (m-(3+(Column.phi:ℝ))*e) + l :=
      max_le (add_nonneg (le_max_left _ _) hl)
        (by linarith only [le_max_right 0 (m-(3+(Column.phi:ℝ))*e)])
    have hn := mul_nonneg HeadPole.gamma_nn ha.1
    linarith only [mul_le_mul_of_nonneg_left h hn,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl ha.2) HeadPole.gamma_nn]
  linarith only [mul_nonneg HeadPole.gamma_nn hl]

namespace SiteRequests.Selection
variable (H : Z.Selection) (E : H.plan.Placed C)
  {a : Fin L.m → ℝ} (ha : H.CompatibleFar a)
  (K : H.Additional C (farPortion L a)) (hr : rateAllowed (L:=L) r)
local notation "𝕗" => farPortion L a

include E ha in
theorem far_total (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.outgoing i U + 𝕗 i U + Z.incoming i U ≤ 3 := by
  obtain ⟨_,_,_,_,hi,_,hc,_⟩ := H.eligible E i hu
  rw [farPortion]
  split
  · rename_i h
    rcases lt_or_ge 0 (a i) with hp|hp
    · rw [h] at hi ⊢
      rw [(ha.2 i hp).1]
      have ht : a i ≤ 1 := (farTarget_spec ha ⟨i,hp⟩).2.2.2.1
      linarith only [ht,hi]
    linarith only [hc,hp]
  linarith only [hc]

def activatedBonus (Z : SiteRequests L) (i : Fin L.m) (U : Piece (n+1)) :=
  gain (Grid.excess x U) (Z.incoming i U + 𝕡 i U) (r i U)

include E ha K hr in
theorem activation_at (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    retainedNet C L (Z.pairAt rx) 𝕘 (H.stopAt 𝕗) U -
      claim x (Z.pairAt rx) (rateMap (L:=L) r) U ≤
    H.enabledAdd 𝕗 𝕖 𝕡 i U - (gamma:ℝ)*(H.outgoing i U + 𝕗 i U +
      Z.incoming i U/2 + 𝕡 i U/2 + pairTax (L:=L) rx i U/2) - activatedBonus rx r Z i U := by
  have hp := (pairPortion_bounds L rx i U).1
  rw [claim,rateMap_eq r i hu,activatedBonus]
  by_cases hroot : 𝕣 ∈ U
  · have he : 0 ≤ Grid.excess x U := by
      rw [child_excess_eq (L.site i) (L.removal_parent i hu)]
      exact (L.site i).child_excess hx (L.removal_parent i hu)
    have hh := gain_half he (add_nonneg (Z.incoming_bounds i U).1 hp) (hr i hu).2
    have h₀ := gain_nn (Grid.excess x U) (Z.pairAt rx U) (hr i hu).1
    have h₁ := mul_le_mul_of_nonneg_left (H.far_total E ha i hu) HeadPole.gamma_nn
    have h₂ := mul_le_mul_of_nonneg_left (pairTax_bound rx i hu) HeadPole.gamma_nn
    rw [retainedNet,ite_eq_left hroot,enabledAdd,ite_eq_left hroot]
    have h0 : Z.pairAt rx U = 0 := by rw [pairAt_eq rx Z i hu,pairIncoming,ite_eq_left hroot]
    rw [h0] at h₀ ⊢
    simp only [HeadSite.surcharge,lt_self_iff_false,ite_false,mul_zero,add_zero]
    linarith only [h₀,h₁,h₂,hh]
  have h := H.enabled_le rx K (H.cap_pair rx E ha.1) i hu
  rw [pairDue,ite_eq_right hroot] at h
  have he := Z.pairAt_eq rx i hu
  rw [pairIncoming,ite_eq_right hroot] at he
  by_cases hs : 𝕣 ∈ largerEnd L i
  · have hne : U ≠ largerEnd L i := fun he => hroot (he.symm ▸ hs)
    rw [ite_eq_left hs,zero_div,add_zero] at h
    rw [ite_eq_left hs,add_zero] at he
    rw [pairTax,ite_eq_left hs,ite_eq_right hne]
    have h' := gain_step (e:=Grid.excess x U) (m:=Z.incoming i U) hp (hr i hu)
    rw [he]
    linarith only [h,h']
  rw [ite_eq_right hs] at h he
  rw [pairTax,ite_eq_right hs]
  rw [he]
  linarith only [h]


include E ha K hr in
theorem activated_sites (hc : IsMetric c) (bonus : Fin L.m → ℝ)
    (hbonus : ∀ i, bonus i ≤ activatedBonus rx r Z i (L.U i) + activatedBonus rx r Z i (L.V i)) :
    (∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
      (retainedNet C L (Z.pairAt rx) 𝕘 (H.stopAt 𝕗) U -
        claim x (Z.pairAt rx) (rateMap (L:=L) r) U)) ≤
      atSites L (fun i => H.enabledNet 𝕗 𝕖 𝕡 i - bonus i) := by
  rw [L.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (L.site i).level).le
  have h₁ := H.activation_at rx r E ha K hr i (U := L.U i) (mem_insert_self _ _)
  have h₂ := H.activation_at rx r E ha K hr i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))
  dsimp only
  rw [enabledNet,H.ordinary_funded i]
  linarith only [h₁,h₂,hbonus i,congrArg (fun z => (gamma:ℝ)*z) (pairTax_sum (L:=L) rx i)]

end SiteRequests.Selection
end Reservations.Assembly
#print axioms Reservations.Assembly.SiteRequests.Selection.activation_at

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed HeadPole
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 4100000
set_option maxRecDepth 5700
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

theorem bonus_price (rx : RationalData x) {Z : SiteRequests 𝕃} (H : Z.Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : H.CompatibleFar a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C)
    (r : Fin (𝕃).m → Piece (n+1) → ℝ) (hr : rateAllowed (L:=𝕃) r)
    (bonus : Fin (𝕃).m → ℝ)
    (hbonus : ∀ i, bonus i ≤ activatedBonus rx r Z i ((𝕃).U i) +
      activatedBonus rx r Z i ((𝕃).V i)) (β : ℝ) :
    retainedCharge hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) β -
      atSites 𝕃 (memberBill 𝕃) ≤
    activationBalance hc hx C ht (activated 𝕃 rx) (Z.pairAt rx) (rateMap (L:=𝕃) r) β +
      atSites 𝕃 (fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
        bonus i) + (R:ℝ)*(𝕃).art := by
  have hcap := H.cap_pair rx E ha.1
  refine (active_price hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) (Z.pairAt rx)
    (rateMap (L:=𝕃) r) (H.enabled_valid rx E hcap P) (rate_allowed r hr) β).trans ?_
  exact add_le_add (add_le_add le_rfl (H.activated_sites rx r E ha K hr hc bonus hbonus)) le_rfl

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.bonus_price
