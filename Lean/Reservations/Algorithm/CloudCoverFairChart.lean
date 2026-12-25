import CloudCoverFairLive
import CloudCoverFairRoute
import Reservations.PaperZeroChart
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The type-zero clearing problem is on a fixed integer grid.
The extra multiplier handles the rational band scales, capacities,
and the factor one half in the directed demand. -/
noncomputable section
namespace Reservations.Paper.Fair.Grid
open Finset Selection Selection.System Parity Selection.System.Transfer Transfer.ZeroData
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9800

def scaleGrid : ℕ := 6840 * 2^2061

theorem scaleGrid_pos : 0 < scaleGrid := by unfold scaleGrid; positivity

theorem dyadic_tick {h z : ℝ} {a : ℕ} (d : Dyadic 2061 h) (nn : 0 ≤ h)
    (e : (6840:ℝ)*z = a) : Tick scaleGrid (h*z) := by
  obtain ⟨n,hn⟩ := d
  have nh : 0 ≤ n := by
    have p : (0:ℝ) ≤ n := hn ▸ mul_nonneg (by positivity) nn
    exact_mod_cast p
  refine ⟨n.toNat*a,?_⟩
  have eq : (n.toNat:ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg nh
  rw [scaleGrid,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,eq,← hn,← e]
  push_cast
  ring

theorem const_tick {z : ℝ} {a : ℕ} (e : (6840:ℝ)*z = a) : Tick scaleGrid z := by
  simpa only [one_mul] using dyadic_tick (Dyadic.one 2061) zero_le_one e

theorem cap_tick (B : Band) (s : Prop) (t : ℝ) (n : Prop) :
    Tick scaleGrid (B.cap s t n) ∧ B.cap s t n ≤ 3 := by
  have e₀ : Tick scaleGrid (8/3) := const_tick (a:=18240) (by norm_num)
  have e₁ : Tick scaleGrid (13/6) := const_tick (a:=14820) (by norm_num)
  have e₂ : Tick scaleGrid (17/8) := const_tick (a:=14535) (by norm_num)
  have e₃ : Tick scaleGrid (25/12) := const_tick (a:=14250) (by norm_num)
  have e₄ : Tick scaleGrid 2 := const_tick (a:=13680) (by norm_num)
  have e₅ : Tick scaleGrid (19/10) := const_tick (a:=12996) (by norm_num)
  have e₆ : Tick scaleGrid (47/24) := const_tick (a:=13395) (by norm_num)
  cases B <;> simp only [Band.cap,baseCap] <;> split_ifs <;> constructor <;>
    first | assumption | norm_num

theorem scale_tick (B : Band) (s t : Prop) {h : ℝ} (d : Dyadic 2061 h) (nn : 0 ≤ h) :
    Tick scaleGrid ((32*h / B.scale s t)/2) := by
  rw [show (32*h / B.scale s t)/2 = h * (16 / B.scale s t) by ring]
  have e₀ := dyadic_tick (z:=16/2) (a:=54720) d nn (by norm_num)
  have e₁ := dyadic_tick (z:=16/3) (a:=36480) d nn (by norm_num)
  have e₂ := dyadic_tick (z:=16/(9/4)) (a:=48640) d nn (by norm_num)
  have e₃ := dyadic_tick (z:=16/(19/8)) (a:=46080) d nn (by norm_num)
  have e₄ := dyadic_tick (z:=16/(5/2)) (a:=43776) d nn (by norm_num)
  cases B <;> simp only [Band.scale] <;> split_ifs <;> assumption

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {T : ZeroData Z}

structure OnChart (T : ZeroData Z) : Prop where
  denominators : ∀ i, ∃ (B : Band) (s t : Prop), T.scale i = B.scale s t
  capacities : ∀ i, Tick scaleGrid (T.room i) ∧ T.room i ≤ 3

theorem chart_ticks (Z : D.Family) (η : J → ℝ) : OnChart (chart Z η) := by
  refine ⟨fun i => ⟨_,_,_,chart_d Z η i⟩,?_⟩
  intro i
  by_cases h : zeroOwner D i
  · rw [chart_c Z η h]
    exact cap_tick _ _ _ _
  simp only [ZeroData.chart,configure,ite_eq_right h,peerRoom]
  split
  · exact ⟨const_tick (a:=0) (by norm_num),by norm_num⟩
  exact ⟨const_tick (a:=3420) (by norm_num),by norm_num⟩

theorem OnChart.demand (hc : OnChart T) (reg : D.Regular) (hh : D.Distinct)
    (e : J × J × J × Bool) : Tick scaleGrid (T.routeData.demand e) := by
  obtain ⟨j,k,i,b⟩ := e
  have d := mass_grid reg hh Z j k i b
  have nn := mass_nn Z j k i b
  have ok (a : J) : Tick scaleGrid ((32*Transfer.mass Z j k i b / T.scale a)/2) := by
    obtain ⟨B,s,t,r⟩ := hc.denominators a
    rw [r]
    exact scale_tick _ _ _ d nn
  simp only [Routing.Scheme.demand,routeData,ZeroData.edge,ZeroData.cost]
  split_ifs
  · rcases max_choice (32*Transfer.mass Z j k i b / T.scale j)
      (32*Transfer.mass Z j k i b / T.scale k) with r|r <;> rw [r] <;> exact ok _
  all_goals first | (apply const_tick (a:=3420);norm_num;done) | (apply const_tick (a:=0);norm_num)

theorem OnChart.route (hc : OnChart T) (reg : D.Regular) (hh : D.Distinct)
    (ok : T.routeData.Fits) :
    ∃ R : T.routeData.Route, ∀ a, (Support R a).card ≤ scaleGrid * 3 := by
  obtain ⟨R,h⟩ := ticks_route scaleGrid_pos ok (hc.demand reg hh)
    (fun a => (hc.capacities a).1)
  refine ⟨R,fun a => ?_⟩
  have bound := (h a).trans (mul_le_mul_of_nonneg_left (hc.capacities a).2 (Nat.cast_nonneg _))
  exact_mod_cast bound

end Reservations.Paper.Fair.Grid
#print axioms Reservations.Paper.Fair.Grid.OnChart.route
