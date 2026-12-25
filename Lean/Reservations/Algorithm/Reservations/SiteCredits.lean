import Reservations.RemovalMap
import Reservations.Fixed

/-!
# Applying the fixed credits at the chosen, realized pair labels
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Column
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
variable (P : Schedules d hx) {T : Labels n}

theorem trial_eq (i : Fin P.m) :
    (P.trial i).x = (P.step i).z x ∧ (P.trial i).b = (P.step i).b x := by
  have h := P.avail i
  have hu := Region.Step.disjoint_uv h
  have ha : Disjoint (P.U i) (P.C i) := h.leftC
  have hs : betweenEdges (P.U i) (P.C i) ⊆ cutEdges (P.U i) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp ha.symm hv⟩)
  have ht : cutSum x (P.U i) - pairSum x (P.U i) (P.C i) =
      (P.step i).z x + (P.step i).b x := by
    have he := h.mass_eq
    change (∑ e ∈ cutEdges (P.U i) \ betweenEdges (P.U i) (P.C i), x e) = _ at he
    rw [sum_sdiff_eq_sub hs,sum_betweenEdges x ha] at he
    exact he
  have hz : (P.step i).z x = pairSum x (P.U i) (P.V i) := sum_betweenEdges x hu
  refine ⟨hz.symm,?_⟩
  change cutSum x (P.U i) - pairSum x (P.U i) (P.V i) - pairSum x (P.U i) (P.C i) = _
  linarith only [hz,ht]

theorem valid (i : Fin P.m) :
    0 ≤ (P.trial i).x ∧ 0 ≤ (P.trial i).b ∧ (P.trial i).b ≤ (theta:ℝ) ∧
      (f:ℝ) ≤ (P.trial i).z := by
  have h : (P.trial i).eligible Incidence.paperPolicy := (P.selected i).eligible
  exact ⟨(P.trial_eq i).1.symm ▸ (P.step i).z_nonneg hx,
    (P.trial_eq i).2.symm ▸ (show 0 ≤ (P.step i).b x from sum_nonneg fun e _ => hx.1 e),
    h.2.1,(Incidence.paperPolicy.threshold_min _).trans h.2.2⟩

variable {P}
namespace Realized
variable (Q : Realized P T)

def rawPrice (i : Fin P.m) := c (Q.plan.a i) / P.price i - 1

theorem raw_bounds (i : Fin P.m) :
    0 ≤ Q.rawPrice i ∧ Q.rawPrice i ≤ (rho:ℝ) := by
  obtain ⟨h₁,h₂⟩ := (Q.prices i).1
  have hp : 0 < P.price i := d.positive _
  rw [d.upper] at h₂
  have ht : c (Q.plan.a i) / P.price i < (mu:ℝ) := (div_lt_iff₀ hp).mpr h₂
  have hm : (mu:ℝ) = 1 + (rho:ℝ) := by simp [mu]
  exact ⟨sub_nonneg.mpr ((one_le_div hp).mpr h₁),by unfold rawPrice; linarith only [ht,hm]⟩

def reserve (i : Fin P.m) := (P.trial i).z * ((rho:ℝ)-max (Q.rawPrice i) (Column.u:ℝ))
def credit (i : Fin P.m) := (if (P.trial i).z < (fH:ℝ) then (PairBudget.lowPayment:ℝ)
    else (PairBudget.highPayment:ℝ)) * Q.reserve i
def fixedLabel (i : Fin P.m) := (P.trial i).x * Q.rawPrice i
def lowAllowance (P : Schedules d hx) (i : Fin P.m) := if (P.trial i).z < (k0:ℝ) then (rho:ℝ)*b/t*(P.trial i).x else 0

theorem fixed_credit (i : Fin P.m) :
    (rho:ℝ)/v*(1-(P.trial i).z) + lowAllowance P i ≤
    Q.credit i + Q.fixedLabel i / (v:ℝ) + (b:ℝ)/t*Q.fixedLabel i + (rho:ℝ)/v*(P.trial i).b := by
  obtain ⟨nx,nb,_,hz⟩ := P.valid i
  obtain ⟨hπ,hρ⟩ := Q.raw_bounds i
  have hm : (P.trial i).x + (P.trial i).b = 1-(P.trial i).z := by
    unfold Incidence.Trial.z
    ring
  have ho : (k0:ℝ) ≤ (fH:ℝ) := by exact_mod_cast (by decide +kernel : k0 ≤ fH)
  have hbt : 0 ≤ (b:ℝ)/t := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ b/t)
  have hs : 0 ≤ (rho:ℝ)*b/t := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ rho*b/t)
  unfold lowAllowance credit reserve fixedLabel
  by_cases h : (P.trial i).z < (fH:ℝ)
  · rw [ite_eq_left h]
    have he := PairBudget.low_credit hz nb hm hπ hρ
    split_ifs <;> linarith only [he,mul_nonneg hs nx]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (h'.trans_le ho))]
    have he := PairBudget.high_credit (le_of_not_gt h) nb hm hπ hρ
    linarith only [he,mul_nonneg hbt (mul_nonneg nx hπ)]

end Realized

def score (P : Schedules d hx) (i : Fin P.m) :=
  (1+(Column.u:ℝ))*(P.trial i).z - (ds:ℝ)*(1+2*(P.trial i).z) - (ds:ℝ)*P.excess i/2

def payment (P : Schedules d hx) (i : Fin P.m) :=
  (Column.P:ℝ)*max (P.score i) 0 - 24.55*max (-(P.score i)) 0

namespace Realized
variable (Q : Realized P T)

theorem gain_eq (i : Fin P.m) :
    Q.gain i = P.price i * (P.score i + Q.reserve i) := by
  have hu : 0 < 1+(Column.u:ℝ) := by linarith [u_pos]
  have e : (1+(Column.u:ℝ))*(Bands.ratio-Q.pairPrice i) =
      (rho:ℝ) - max (Q.rawPrice i) (Column.u:ℝ) := by
    have hds : (ds:ℝ) = (rho:ℝ)-(Column.u:ℝ) := by simp [ds]
    rw [Bands.ratio,pairPrice,surcharge,hds,mul_sub,mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hu.ne']
    change _ - max 0 (Q.rawPrice i - (Column.u:ℝ)) = _
    rcases le_total (Q.rawPrice i) (Column.u:ℝ) with le|ge
    · rw [max_eq_left (sub_nonpos.mpr le),max_eq_right le]; ring
    · rw [max_eq_right (sub_nonneg.mpr ge),max_eq_left ge]; ring
  rw [gain,Incidence.sitePrice,score,reserve,← e]
  ring
end Realized
end Reservations.Bands.Schedules
