import Reservations.SiteHeadOrdinary
import Reservations.SiteHeadShift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Charging the site comparison at arrival rather than formation
This calculation allows any credited subamount, including zero
when no incoming estimate is used. No division by an arrival
price or an excess is necessary.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 3800000

def surcharge (e m : ℝ) := if 0 < m then max 0 (halfExtra e) else 0

theorem surcharge_nn (e m : ℝ) : 0 ≤ surcharge e m := by
  unfold surcharge
  split
  · exact le_max_left _ _
  exact le_rfl

theorem arrival_transfer {b a k i m r w e : ℝ}
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hi : 0 ≤ i) (hm : m ≤ i)
    (h : b = (chi:ℝ)*a - (1-(chi:ℝ))*k) :
    b * (headCoeff*(i-m/2)+surcharge e m) +
      ((gamma:ℝ) * (a * (r - (i+w))) + (gamma:ℝ)*rho*k*(i/2)) ≤
      a*((gamma:ℝ)*(r-w-m/2)+(chi:ℝ)*surcharge e m) := by
  have hb' : b ≤ (chi:ℝ)*a := h.trans_le (sub_le_self _ (mul_nonneg
    (show 0 ≤ 1-(chi:ℝ) by norm_num [chi,mu,rho]) hk))
  have heq : (mu:ℝ)*b + (rho:ℝ)*k = a := by
    rw [h]
    norm_num [chi,mu,rho]
    ring
  have hprice := mul_le_mul_of_nonneg_right hb' (surcharge_nn e m)
  have hk' := mul_nonneg (mul_nonneg gamma_nn (show 0 ≤ (rho:ℝ) by norm_num [rho])) hk
  have hv := mul_nonneg hk' (sub_nonneg.mpr hm)
  unfold headCoeff
  linarith only [hprice,hv,congrArg (fun z => (gamma:ℝ)*(i-m/2)*z) heq]

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (C : ChildTrees d) (L : d.Schedules hx) (root : Fin n)
  (m : Piece n → ℝ)

def ValidCredit : Prop :=
  ∀ U ∈ L.removals, 0 ≤ m U ∧ m U ≤ inbound C U ∧
    (m U = 0 ∨ ordinaryRange (Grid.excess x U) (m U))

def siteDebit (U : Piece n) :=
  headCoeff*(inbound C U-m U/2)+surcharge (Grid.excess x U) (m U)

def siteNet (U : Piece n) :=
  (gamma:ℝ)*(rootOrRestore x root U - outbound C L U - m U/2) +
    (chi:ℝ)*surcharge (Grid.excess x U) (m U)

theorem site_transfer (hc : IsMetric c) (ok : ValidCredit C L m) {U : Piece n}
    (hU : U ∈ members c ∩ L.removals) :
    birth hc d.u U * siteDebit C m U + ((gamma:ℝ)*opened C L hc root U +
      (gamma:ℝ)*rho*skipped hc d.u U*(inbound C U/2)) ≤
      arrival hc d.u U * siteNet C L root m U := by
  obtain ⟨hu,hm⟩ := mem_inter.mp hU
  obtain ⟨_,hb,hk,_⟩ := prices_nn hc (shift_ok d) hu
  exact arrival_transfer hb hk (inbound_nn C hx U) (ok U hm).2.1 (birth_price hc (shift_ok d) hu)

theorem zero_valid : ValidCredit C L (fun _ => 0) :=
  fun U _ => ⟨le_rfl,inbound_nn C hx U,Or.inl rfl⟩

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.site_transfer
