import Reservations.PaperZeroData

/-!
# State adjustment of the eligible endpoint (§13)

An eligible endpoint can hold at most one half of the initial
unit. Its share is multiplied by 1+η in C and 1−η in B. The
remaining share at the type-zero endpoint has swing at most 2/3.
Summation over the two peer states restores the initial shares.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z) (R : T.routeData.Route)
    {j k : J} {r : J × Bool}

def factor (j : J) (C : Bool) := if C then 1 + T.η j else 1 - T.η j

theorem factor_bounds (j : J) (C : Bool) : 0 ≤ T.factor j C ∧ T.factor j C ≤ 2 := by
  unfold factor
  have u := T.shift j
  split <;> constructor <;> linarith

def initial (j k : J) (r : J × Bool) (C B : Bool) :=
  if boundary D j k r then T.factor j C * R.part j k r
  else if boundary D k j r then 1 - T.factor k B * R.part k j r
  else R.part j k r

theorem exclusive (h : boundary D j k r) : ¬boundary D k j r := fun e => h.1 e.2.1

theorem initial_nn (j k : J) (r : J × Bool) (C B : Bool) : 0 ≤ T.initial R j k r C B := by
  unfold initial
  split
  · exact mul_nonneg (T.factor_bounds j C).1 (R.bounds _ _ _).1
  split
  next h =>
    have pay := mul_le_mul (T.factor_bounds k B).2 (T.part_small R h)
      (R.bounds _ _ _).1 (by norm_num)
    linarith only [pay]
  exact (R.bounds _ _ _).1

theorem initial_complement (j k : J) (r : J × Bool) (C B : Bool) :
    T.initial R j k r C B + T.initial R k j r B C = 1 := by
  by_cases h : boundary D j k r
  · simp [initial,h,exclusive h]
  by_cases e : boundary D k j r
  · simp [initial,h,e]
  simpa [initial,h,e] using R.complement j k r

theorem initial_swing (j k : J) (r : J × Bool) (C B B' : Bool) :
    |T.initial R j k r C B - T.initial R j k r C B'| ≤ 2/3 := by
  by_cases h : boundary D k j r
  · have nn := mul_nonneg (T.shift k).1 (R.bounds k j r).1
    have bd := mul_le_mul (T.shift k).2 (T.part_small R h) (R.bounds _ _ _).1 (by norm_num)
    rw [abs_le]
    cases B <;> cases B' <;> simp only [initial,h,exclusive h,factor,↓reduceIte,
      Bool.false_eq_true] <;> constructor <;> linarith only [nn,bd]
  simp only [initial,ite_eq_right h,sub_self,abs_zero]
  norm_num

def fixed : FixedShares Z where
  val j k i b C B := T.initial R j k (i,b) C B
  nn j k i b C B := T.initial_nn R j k (i,b) C B
  complement j k i b C B := T.initial_complement R j k (i,b) C B
  swing j k i b C B B' _ := T.initial_swing R j k (i,b) C B B'

theorem left_average (z : zeroOwner D j) (C : Bool) :
    (∑ B : Bool, mass Z j k r.1 r.2 / 2 *
      (if StateTable.forced D k then 1 else T.initial R j k r C B)) =
    mass Z j k r.1 r.2 * R.part j k r := by
  by_cases edge : siteEdge D j k r
  case neg => simp [no_site_mass Z _ _ _ edge]
  have off : ¬boundary D j k r := fun h => h.1 z
  by_cases b : boundary D k j r
  · by_cases f : StateTable.forced D k
    · have eq := T.part_room R b
      rw [T.forced k f] at eq
      have one : R.part j k r = 1 := by linarith only [R.complement j k r,eq,(R.bounds k j r).1]
      rw [Fintype.sum_bool,one]
      simp only [f,↓reduceIte]
      ring
    simp only [Fintype.sum_bool,f,initial,off,b,↓reduceIte,factor,Bool.false_eq_true]
    rw [show R.part j k r = 1-R.part k j r by linarith only [R.complement j k r]]
    ring
  have nf : ¬StateTable.forced D k := fun f => b
    ⟨fun h => h.1 (forced_repr f),z,(siteEdge_symm _ _ _ _).mp edge⟩
  simp only [Fintype.sum_bool,nf,initial,off,b,↓reduceIte]
  ring

theorem fee (z : zeroOwner D j) (C : Bool) :
    32 * (T.fixed R).zeroFee j C =
      ∑ k, ∑ r, cost Z j k r * R.part j k r := by
  unfold FixedShares.zeroFee fixed
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  refine Eq.trans (congrArg ((32:ℝ) * ·) (T.left_average R (k:=k) (r:=r) z C)) ?_
  rw [cost,mul_assoc]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.fee
