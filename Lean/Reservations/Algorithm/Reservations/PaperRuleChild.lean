import Reservations.PaperRecordShapes
import Reservations.TransferDemands

/-!
# The two children in rule 3

The parent of the lower double has a child at each orientation.
The child restriction excludes a double there. This determines the
parent layout 200 and the two possible child layouts 320 and 321.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ResidualPair
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {r : A} (P : ResidualPair D r) {i : J}

theorem rule_three_kind (hh : D.Distinct) (rest : D.ChildRestriction)
    (low : D.mark i = D.value P.k P.d + D.value P.z P.f)
    (own : ∃ y, D.mark y = r) :
    ¬D.Double P.k ∧ D.pairedChild P.k := by
  obtain ⟨y,hy⟩ := own
  have child (b : Bool) : D.HasChild P.k b (D.value P.z P.f) := by
    by_cases h : b = P.d
    · exact ⟨i,by rwa [h]⟩
    have hb : b = !P.d := by cases b <;> cases e : P.d <;> simp_all
    exact ⟨y,by rw [hb,hy];exact P.right⟩
  have child' (b : Bool) : D.HasChild P.k b (D.value P.t P.e) :=
    (D.child_switch _ _ P.owner).mpr (child _)
  have ne := P.distinct hh
  have nh : D.ht P.t ≠ D.ht P.z := fun e => ne (D.inj e)
  rcases lt_or_gt_of_ne nh with lt|lt
  · have h := P.owner.trans (add_comm _ _)
    exact ⟨fun d => rest _ _ _ _ _ lt h d ⟨child _,child _⟩,
      ⟨_,_,_,_,lt,h,child' _,child' _⟩⟩
  exact ⟨fun d => rest _ _ _ _ _ lt P.owner d ⟨child' _,child' _⟩,
    ⟨_,_,_,_,lt,P.owner,child _,child _⟩⟩

theorem rule_three_layout (hh : D.Distinct) (Z : D.Family) (rest : D.ChildRestriction)
    (low : D.mark i = D.value P.k P.d + D.value P.z P.f)
    (own : ∃ y, D.mark y = r) :
    number (Z i).code = 320 ∨ number (Z i).code = 321 := by
  obtain ⟨nd,paired⟩ := P.rule_three_kind hh rest low own
  have kind : D.kind P.k = 2 := by simp [kind,nd,paired]
  have eq : D.mark i = D.value P.k (!P.d) + D.value P.t P.e := by
    rw [low,←cancel_left P.left,←cancel_left P.right]
    abel
  have dbl : D.Double i := ⟨_,_,_,_,_,_,P.zk,P.tk,low,eq⟩
  cases Z i with
  | empty no => exact (no (D.double_repr _ dbl)).elim
  | single v => exact (v.single dbl).elim
  | double v =>
    have he := D.inj (D.unique_top (D.repr_top _ _ v.lt v.left) (D.repr_top _ _ P.zk low))
    rw [Profile.code,he,kind]
    cases v.flag <;> decide

end Reservations.Selection.System.Transfer.ResidualPair
