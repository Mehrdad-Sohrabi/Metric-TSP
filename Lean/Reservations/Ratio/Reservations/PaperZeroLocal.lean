import Reservations.PaperZeroAdjust

/-!
# Local capacity test for the initial flow

Internal edges are paid at scale d. On a represented incidence the
actual difference from d multiplies a share between 1−C_k and 1.
Taking the larger endpoint of this interval retains the negative
savings at a special vertex. The test uses the actual live masses.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z) (R : T.routeData.Route)
    {j k : J} {r : J × Bool}

def correction (j k : J) (r : J × Bool) :=
  if boundary D k j r then
    let x := cost Z j k r - T.scale j
    max x (x * (1-T.room k))
  else 0

def margin (j : J) := ∑ k, ∑ r, T.correction j k r

def Local : Prop := ∀ j, zeroOwner D j → incident D j →
  8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8

theorem local_edge (z : zeroOwner D j) (k : J) (r : J × Bool) :
    cost Z j k r * R.part j k r ≤
      T.scale j * (T.edge j k r * R.part j k r) + T.correction j k r := by
  by_cases e : siteEdge D j k r
  case neg =>
    have no : ¬boundary D k j r := fun h => e ((siteEdge_symm _ _ _ _).mpr h.2.2)
    simp [edge,e,correction,no,cost,no_site_mass Z _ _ _ e]
  by_cases k₀ : zeroOwner D k
  · have unit : cost Z j k r / T.scale j ≤ T.edge j k r := by
      simp only [edge,e,z,k₀,and_self,↓reduceIte]
      exact le_max_left _ _
    have a := (div_le_iff₀ (T.pos j)).mp unit
    have b : ¬boundary D k j r := fun h => h.1 k₀
    rw [correction,ite_eq_right b,add_zero,←mul_assoc,mul_comm (T.scale j)]
    exact mul_le_mul_of_nonneg_right a (R.bounds _ _ _).1
  have h : boundary D k j r := ⟨k₀,z,(siteEdge_symm _ _ _ _).mp e⟩
  have lower : 1-T.room k ≤ R.part j k r := by
    linarith only [R.complement j k r,T.part_room R h]
  rw [correction,ite_eq_left h,T.edge_symm,T.unit h,one_mul]
  let x := cost Z j k r - T.scale j
  have bd : x * R.part j k r ≤ max x (x * (1-T.room k)) := by
    rcases le_total 0 x with a|a
    · exact le_max_of_le_left (mul_le_of_le_one_right a (R.bounds _ _ _).2)
    exact le_max_of_le_right (mul_le_mul_of_nonpos_left lower a)
  unfold x at bd
  dsimp only
  linarith only [bd]

theorem local_charge (z : zeroOwner D j) (C : Bool) :
    32 * (T.fixed R).zeroFee j C ≤ T.scale j * T.room j + T.margin j := by
  have scaled : T.scale j * (∑ k, ∑ r, T.edge j k r * R.part j k r) ≤ T.scale j * T.room j :=
    mul_le_mul_of_nonneg_left (R.budget j) (T.pos j).le
  refine le_trans ?_ (add_le_add_left scaled _)
  rw [T.fee R z C,mul_sum,margin,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun r _ => T.local_edge R z k r

theorem zero_paid (reg : D.Regular) (hh : D.Distinct) (localTest : T.Local) :
    (T.fixed R).ZeroPaid := by
  intro j M top no incident C
  have z : zeroOwner D j :=
    ⟨no,fun un => un M (D.unique_top top (D.height_top reg (hh.nz _)))⟩
  linarith only [T.local_charge R z C,localTest j z incident]

theorem correction_nonpos (massBound : cost Z j k r ≤ T.scale j) :
    T.correction j k r ≤ 0 := by
  unfold correction
  split
  next h =>
    exact max_le (sub_nonpos.mpr massBound)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr massBound)
        (by linarith only [T.small k h.1]))
  exact le_rfl

theorem last_row (costBound : ∀ k r, cost Z j k r ≤ 3) (d : T.scale j = 3)
    (cap : 8 * tripleRate D j + 3 * T.room j ≤ 8) :
    8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8 := by
  have h : T.margin j ≤ 0 :=
    sum_nonpos fun k _ => sum_nonpos fun r _ =>
      T.correction_nonpos ((costBound k r).trans_eq d.symm)
  rw [d]
  linarith only [cap,h]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.zero_paid
