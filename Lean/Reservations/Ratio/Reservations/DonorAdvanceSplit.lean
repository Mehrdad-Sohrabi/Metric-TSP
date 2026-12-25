import Reservations.DonorAdvanceCombined
import Reservations.DonorAdvanceChoice
import Reservations.DonorAdvanceMatePay

/-! # §13. Split the unused low-double reservation between competing requests -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i l : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def unused (h : hasEntry Z j) : SharedBits.Event J A := fun x s =>
  primaryPanel (entry h).B x s ∧ ¬primary Z j x s

def claim (h : hasEntry Z j) (k : J) : SharedBits.Event J A :=
  call Z (entry h).B (singletonRow D j k)

def cost (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  if h : hasEntry Z j then ticks D (claim h k) else MatePay.cost Z raw j k

include reg hh in
theorem unchanged (h : ¬hasEntry Z j) :
    Isolated.revise Z (count Z raw) j = Isolated.revise Z (Adaptive.count Z raw) j := by
  have off : ¬active Z j := by
    rintro ⟨⟨p,hp,g,_⟩⟩
    exact h (present reg hh hp g)
  simp only [Isolated.revise,count,Adaptive.count,ite_eq_right h,dite_eq_right off]

theorem nonnegative (h : hasEntry Z j) : 0 ≤ cost Z raw j k := by
  rw [cost,dite_eq_left h]
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 32768)
  rw [←D.mean_const 0]
  exact D.mean_mono fun _ _ => ind_nonneg _

include reg hh
theorem available (mat : matched Z raw) (h : hasEntry Z j) (a : Adj Z j k) :
    ticks D (unused h) ≤ surplus Z (Isolated.revise Z (count Z raw)) j := by
  let T := entry h
  have lt := DoubleSheet.low_side reg hh T.B T.good.1
  obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
  rw [surplus,ite_eq_left a.actual_path,local_single _ T.p T.hp,revised h,
    firstCount,ite_eq_left T.good.2.1.repr,mat j h,←(entry h).l.main_count]
  apply le_trans _ (le_max_right ..)
  rw [le_sub_iff_add_le]
  apply le_trans _ (LowerPanel.Joint.count T.B reg hh lt T.good.2.2 T.fit hit (fun w y => y + w 0))
  unfold primaryCount chargeMean ticks
  rw [←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change _ ≤ ind (primaryPanel T.B x s)
  by_cases r : primary Z j x s
  · by_cases z : x (D.mark j) = 0
    · have v := primary_mem T.B reg hh lt T.good.2.2 T.hp off T.good.2.1.repr z r
      simp [ind,unused,miss,r,z,v]
    simp only [ind,unused,miss,r,z,not_true_eq_false,and_false,↓reduceIte,zero_mul,zero_add]
    exact ind_nonneg _
  simp [ind,unused,r,T]

theorem splits [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw) (mat : matched Z raw) :
    Splits Z (Isolated.revise Z (count Z raw)) (cost Z raw) := by
  have base := MatePay.splits reg hh hg pre
  constructor
  · intro j k a
    by_cases h : hasEntry Z j
    · exact nonnegative h
    rw [cost,dite_eq_right h]
    exact base.nn a
  · intro j k a
    by_cases h : hasEntry Z j
    · rw [cost,dite_eq_left h]
      exact (ticks_mono fun _ _ u => ⟨u.1,u.2.2.2.1⟩).trans (available reg hh mat h a)
    obtain ⟨p,hp⟩ := a.is_single
    simpa only [cost,dite_eq_right h,surplus,local_single _ p hp,unchanged reg hh h] using base.one a
  intro j k l a v ne
  by_cases h : hasEntry Z j
  · rw [cost,cost,dite_eq_left h,dite_eq_left h]
    let T := entry h
    obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    rw [surplus,ite_eq_left a.actual_path,local_single _ T.p T.hp,revised h,
      firstCount,ite_eq_left T.good.2.1.repr,mat j h]
    exact (le_sub_iff_add_le'.mpr (combined reg hh T.good T.fit T.hp off
      (nonsingleton hh ne))).trans (le_max_right ..)
  obtain ⟨p,hp⟩ := a.is_single
  simpa only [cost,dite_eq_right h,surplus,local_single _ p hp,unchanged reg hh h] using base.two a v ne

theorem local_menus (mat : matched Z raw) (v : LocalMenus Z (RSingle.raised Z raw) M) :
    LocalMenus Z (count Z raw) (select Z M) := by
  intro j k a p hp r
  by_cases h : hasEntry Z j
  · obtain ⟨B,l,good,_,m,c⟩ := present_data (M:=M) hp h
    rw [m,revised h,firstCount,ite_eq_left r,mat j h,c]
    exact realizes reg hh good
  rw [select,dite_eq_right h]
  simpa only [Isolated.revise,count,ite_eq_right h] using v a p hp r

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.splits
