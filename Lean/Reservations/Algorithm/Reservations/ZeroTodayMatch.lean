import Reservations.ZeroTodayWheel
import Reservations.ZeroTodayMask

/-!
# §13. Two compatible crossings suffice outside H*

The within-side pairs use five homogeneous equations. A crossing uses
six. Feasible pairs therefore cost at least 1/64 and 1/128 respectively.
Only a matching of two crossings is needed.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p q a b d e : Bool}

def compatible (B : Arm D j M p) (C : Arm D j M q) :=
  ∃ x : Mask A, x (D.mark j) = 0 ∧ ticketMask B x ∧ ticketMask C x

theorem compatible_cross (reg : D.Regular)
    {B : Arm D j M p} {C : Arm D j M (!p)} (h : compatible B C) :
    1/128 ≤ sharedProb B C := by
  obtain ⟨v,hj,⟨m,bu,bt,active⟩,⟨_,cu,ct,_⟩⟩ := h
  let ix : Fin 6 → J := ![j,M,B.u,B.t,C.u,C.t]
  have van : ∀ i ∈ (univ : Finset (Fin 6)), v (D.mark (ix i)) = 0 := by
    intro i _
    fin_cases i <;> first | exact hj | exact m | exact bu | exact bt | exact cu | exact ct
  have eq (x : Mask A) :
      miss (D.mark j) x * ind (ticketMask B x ∧ ticketMask C x) =
      (∏ i, miss (D.mark (ix i)) x) * ind (x (remRow D j M p) ≠ 0) := by
    by_cases z : x (D.mark M) = 0
    · have h : x (remRow D j M (!p)) = x (remRow D j M p) := by
        rw [←rem_flip,map_add,z,add_zero]
      simp only [ticketMask,h,Fin.prod_univ_succ,ix,Matrix.cons_val_zero,Matrix.cons_val_succ,
        Fin.prod_univ_zero,mul_one,miss,←ind_and]
      exact ind_iff (by tauto)
    simp [ticketMask,z,Fin.prod_univ_succ,ix,miss,ind]
  unfold sharedProb maskProb
  rw [funext eq]
  apply le_trans _ (mask_lower reg univ (fun i => D.mark (ix i))
    (fun _ _ => D.mark_below _) v van (D.below_add (D.mark_below j) (D.value_below M p)) active)
  norm_num

theorem compatible_side (reg : D.Regular) {B C : Arm D j M p}
    (h : compatible B C) : 1/64 ≤ sharedProb B C := by
  obtain ⟨v,hj,⟨m,bu,bt,active⟩,⟨_,_,ct,_⟩⟩ := h
  let ix : Fin 5 → J := ![j,M,B.u,B.t,C.t]
  have van : ∀ i ∈ (univ : Finset (Fin 5)), v (D.mark (ix i)) = 0 := by
    intro i _
    fin_cases i <;> first | exact hj | exact m | exact bu | exact bt | exact ct
  have eq (x : Mask A) :
      miss (D.mark j) x * ind (ticketMask B x ∧ ticketMask C x) =
      (∏ i, miss (D.mark (ix i)) x) * ind (x (remRow D j M p) ≠ 0) := by
    simp only [ticketMask,← B.same_top C,Fin.prod_univ_succ,ix,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.prod_univ_zero,mul_one,miss,←ind_and]
    exact ind_iff (by tauto)
  unfold sharedProb maskProb
  rw [funext eq]
  apply le_trans _ (mask_lower reg univ (fun i => D.mark (ix i))
    (fun _ _ => D.mark_below _) v van (D.below_add (D.mark_below j) (D.value_below M p)) active)
  norm_num

theorem rate_matching (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (bc : B.t ≠ C.t) (wx : W.t ≠ X.t)
    (h : compatible B C) (g : compatible W X)
    (cross : compatible B W ∧ compatible C X ∨ compatible B X ∧ compatible C W) :
    tripleRate D j ≤ 13/32 := by
  have upper := compatible_side reg h
  have lower := compatible_side reg g
  rcases cross with ⟨l,r⟩|⟨l,r⟩
  · linarith only [combine_cycle reg hh top no low B C W X bc wx,upper,lower,
      compatible_cross reg l,compatible_cross reg r]
  have rev : sharedProb X W = sharedProb W X := by simp only [sharedProb,and_comm]
  linarith only [combine_cycle reg hh top no low B C X W bc wx.symm,upper,lower,rev,
    compatible_cross reg l,compatible_cross reg r]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.rate_matching
