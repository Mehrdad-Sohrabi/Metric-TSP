import CloudThirdBudget

/-! Full local certificate with the additional high-representation credit. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Budgeted (j : J) (h : Hint J) (L b d : ℝ) : Prop :=
    D.debitAt j L ≤ b ∧ D.pairAt j L - 8*(1-D.bias j)*(factor h-1)*L ≤ d

variable {j : J} {h : Hint J} {L b z : ℝ}

theorem budget_regular (hw : D.Within j L) (hv : D.NewBudget j L b z) :
    D.Budgeted j h L b z :=
  ⟨hv.1, (sub_le_self _ (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (D.bias_range j).2))
    (sub_nonneg.mpr (factor_ge h))) hw.1)).trans hv.2⟩

theorem budget_tall (hh : D.Distinct) (hc : D.Coordinates) (hw : D.Within j L)
    {i l : J} {d : Bool} (ht : D.tall j i l d) (hn : ¬D.Double j) :
    D.Budgeted j (some (i,l,d)) L b₁ D₁ := by
  obtain ⟨hl,⟨b,ha⟩,h₀⟩ := ht
  have hz : D.bias j = sig := ite_eq_left (show D.Represented (D.mark j) from ⟨i,l,b,d,hl,ha⟩)
  have hd : D.Nonslot (D.mark i + D.value l d) := by
    intro k e he
    have hv : D.mark j+D.value i (!b) = D.value k e := by
      rw [ha,add_right_comm,D.partner,he]
    obtain ⟨eq,hk⟩ := D.repr_from (D.repr_top b d hl ha) (!b) e hv
    exact hn ⟨i,l,k,b,d,e,hl,hk,ha,eq⟩
  obtain ⟨m,hm⟩ := hc _ (hh.nz i)
  have hm' : D.ht l ≤ m := le_of_not_gt fun hk => h₀ (fun n he => hm.1 _ (hk.trans_le he))
  have hA : D.debitAt j L ≤ b₁ := by
    linarith only [D.triple_limit hh hc j i l b d hl hw ha,D.X_high hh hc i l d hl hm hm' hd]
  refine ⟨hA,?_⟩
  have hu := D.mark_upper hh hc j
  rw [pairAt,hz]
  unfold debitAt at hA ⊢
  norm_num [factor,D₁,b₁,q,lowQ,eta,sig] at hu hA ⊢
  linarith only [hu,hA]

theorem budgeted (hh : D.Distinct) (hc : D.Coordinates) (hw : D.Within j L)
    (hhint : D.advised j h) : D.Budgeted j h L (D.markCap j) (D.jointCap j) := by
  unfold markCap jointCap
  by_cases hd : D.Double j
  · rw [ite_eq_left hd,ite_eq_left hd]
    obtain ⟨i,k,l,b,d,e,hk,hl,h₁,h₂⟩ := hd
    exact D.budget_regular hw (D.double_limit hh hc j i k l hw b d e hk hl h₁ h₂)
  rw [ite_eq_right hd,ite_eq_right hd]
  by_cases hr : D.Represented (D.mark j)
  · rw [ite_eq_left hr,ite_eq_left hr]
    rcases h with _|⟨i,l,d⟩
    · obtain ⟨i,l,b,d,hlt,ha⟩ := hr
      have hl : D.Below (D.ht l) (D.mark i) := by
        by_contra hn
        exact hhint i l d ⟨hlt,⟨b,ha⟩,hn⟩
      exact D.budget_regular hw (D.low_limit hh hc j i l b d hlt ha hw hl)
    exact D.budget_tall hh hc hw hhint hd
  rw [ite_eq_right hr,ite_eq_right hr]
  apply D.budget_regular hw
  cases ho : D.markedLead (D.mark j) with
  | none =>
    have he : D.capped 3 [j] (D.mark j) 0 := by
      rw [capped,D.collapse_unmarked _ _ _ _ _ hc (Nat.zero_le _) (hh.nz j) ho]
      norm_num [tailCost]
    have hl := D.limit_capped hw le_rfl he
    have hz : L = 0 := by linarith only [hl,hw.1]
    obtain ⟨k,ht⟩ := hc _ (hh.nz j)
    have hzero : D.c (D.mark j) = 0 := D.unmarked_zero D.bias
      (D.lower_top ht (D.mark_below j)) ht (D.markedLead_empty ho ht)
    norm_num [NewBudget,pairAt,debitAt,hz,hzero,b₀,D₀,q,sig,eta,highS]
  | some i =>
    have ht := (D.markedLead_eq _ _).mp ho
    by_cases hs : D.special j i
    · exact D.special_limit hh hc j i ht hr hw hs
    exact D.four_limit hh hc j i ht hr hw hs
end Reservations.Selection.System
#print axioms Reservations.Selection.System.budgeted
