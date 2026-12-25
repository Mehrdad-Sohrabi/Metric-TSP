import Reservations.ProposalNextEarnings
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Applying the saving at the child that generated it

A member has at most one incoming region. The sum of the savings over
final children is therefore an arrival-price sum. The skipped part of the
arrival price is nonnegative, so the remaining part can pay a charge at birth.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Column Grid Bands HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) {U : Piece (n+1)}

/-- Outer mass in the unique incoming region, or zero when there is none. -/
def incomingOuter (d : Bands c x) (U : Piece (n+1)) :=
  if h : ∃ R : d.Region, U ∈ R.children then h.choose.outer U else 0

theorem incomingOuter_eq {R : d.Region} (hU : U ∈ R.children) :
    incomingOuter d U = R.outer U := by
  have h : ∃ R : d.Region, U ∈ R.children := ⟨R,hU⟩
  rw [incomingOuter,dif_pos h,child_unique h.choose_spec hU]

theorem incomingOuter_nn (hx : x ∈ subtourLP (n+1)) (U : Piece (n+1)) :
    0 ≤ incomingOuter d U := by
  unfold incomingOuter
  split
  · exact Bands.Region.outer_nn _ hx _
  exact le_rfl

def childReturn (U : Piece (n+1)) : ℝ :=
  if U ∈ L.removals then 0 else saved (Grid.excess x U) (incomingOuter d U)

theorem childReturn_nn (U : Piece (n+1)) : 0 ≤ childReturn L U := by
  unfold childReturn
  split
  · exact le_rfl
  exact saved_nn (incomingOuter_nn hx _) _

theorem childReturn_root : childReturn L univ = 0 := by
  unfold childReturn
  split
  · rfl
  norm_num [saved,Grid.excess,y]

theorem childReturn_high (hm : U ∉ L.removals) (hl : (y:ℝ) < Grid.excess x U)
    (hu : Grid.excess x U ≤ 2) :
    (mu:ℝ)*childReturn L U = headCoeff *
      (if incomingOuter d U ≤ 1 then incomingOuter d U else 0.7115) := by
  rw [childReturn,ite_eq_right hm,saved,ite_eq_left ⟨hl,hu⟩]
  unfold headCoeff
  split <;> ring

theorem savings_eq_children (P : d.Region) :
    P.price*savings L P = ∑ U ∈ P.children, P.price*childReturn L U := by
  have hf : (L.localPlan P).final = P.children.filter (· ∉ L.removals) := by
    ext U
    rw [mem_filter]
    exact ⟨fun h => ⟨(L.localPlan P).final_sub h,
      (L.final_iff_not_removed ((L.localPlan P).final_sub h)).mp h⟩,
      fun h => (L.final_iff_not_removed h.1).mpr h.2⟩
  rw [savings,hf,mul_sum,sum_filter]
  refine sum_congr rfl fun U hU => ?_
  rw [childReturn,incomingOuter_eq hU]
  by_cases h : U ∈ L.removals <;> simp only [h,not_true_eq_false,not_false_eq_true,
    ite_false,ite_true,mul_zero]

theorem savings_eq_arrivals (hc : IsMetric c) :
    (∑ P : d.Region, P.price*savings L P) =
      ∑ U ∈ members c, arrival hc d.u U * childReturn L U := by
  rw [← sum_children]
  exact sum_congr rfl fun P _ => savings_eq_children L P

theorem savings_at_birth (hc : IsMetric c) :
    (∑ P : d.Region, P.price*((mu:ℝ)*childReturn L P.P)) ≤
      ∑ P : d.Region, P.price*savings L P := by
  rw [savings_eq_arrivals L hc,← sum_birth hc d (fun U => (mu:ℝ)*childReturn L U)
    (by rw [childReturn_root,mul_zero])]
  refine sum_le_sum fun U hU => ?_
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have hp : 0 < (rho:ℝ) := by norm_num [rho]
  have hl : (mu:ℝ)*birth hc d.u U ≤ arrival hc d.u U :=
    sub_nonneg.mp (by simpa only [zero_mul] using ((le_div_iff₀ hp).mp hk))
  rw [← mul_assoc,mul_comm _ (mu:ℝ)]
  exact mul_le_mul_of_nonneg_right hl (childReturn_nn L U)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.childReturn_high
#print axioms Reservations.Laminar.HeadSite.savings_at_birth
