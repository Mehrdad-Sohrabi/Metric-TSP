import Reservations.ProposalNextCells
import Reservations.ProposalNextAccept
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Coverage of the high rectangle by the kernel-checked branches -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
set_option maxHeartbeats 2300000
set_option maxRecDepth 7200

def Covered (k : ℕ) (m e : ℝ) : Prop :=
  ∃ a b l r, a ≤ m ∧ m ≤ b ∧ 0.4 ≤ l ∧ l ≤ e ∧ e ≤ r ∧ r ≤ 2 ∧
    Pass k (den k) a b l r

theorem val_le {a b : ℤ} : val a ≤ val b ↔ a ≤ b := by
  rw [val,val,div_le_div_iff_of_pos_right (by norm_num),Int.cast_le]

theorem cover_of_test {k n : ℕ} {m e : ℝ} {a b l r : ℤ}
    (ha : val a ≤ m) (hb : m ≤ val b) (hl : 0.4 ≤ val l)
    (hl' : val l ≤ e) (hr' : e ≤ val r) (hr : val r ≤ 2)
    (h : test k n a b l r = true) : Covered k m e := by
  induction n generalizing a b l r with
  | zero =>
    exact ⟨_,_,_,_,ha,hb,hl,hl',hr',hr,pass_of_accepts (hl'.trans (hr'.trans hr)) h⟩
  | succ d ih =>
    rw [test,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨_,_,_,_,ha,hb,hl,hl',hr',hr,pass_of_accepts (hl'.trans (hr'.trans hr)) h⟩
    split at h
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases le_total m (val ((a+b)/2)) with hm|hm
      · exact ih ha hm hl hl' hr' hr h₁
      exact ih hm hb hl hl' hr' hr h₂
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    have hle := val_le.mp (hl'.trans hr')
    rcases le_total e (val ((l+r)/2)) with he|he
    · exact ih ha hb hl hl' he ((val_le.mpr (by omega)).trans hr) h₁
    exact ih ha hb (hl.trans (val_le.mpr (by omega))) he hr' hr h₂

theorem covered {k : ℕ} {m e : ℝ} (hk : k ≤ 19)
    (hm₀ : 0 ≤ m) (hm : m ≤ 0.7115) (he₀ : 0.4 ≤ e) (he : e ≤ 2) :
    Covered k m e := by
  have h := certified k hk
  rw [grid,Bool.and_eq_true,Bool.and_eq_true] at h
  have ha : val 0 ≤ m := by norm_num [val]; exact hm₀
  have hb : m ≤ val 3730309120 := by norm_num [val] at hm ⊢; exact hm
  rcases le_total e 1 with h₁|h₁
  · refine cover_of_test ha hb ?_ ?_ ?_ ?_ h.1.1 <;> norm_num [val] <;> linarith
  rcases le_total e 1.6 with h₂|h₂
  · refine cover_of_test ha hb ?_ ?_ ?_ ?_ h.1.2 <;> norm_num [val] <;> linarith
  refine cover_of_test ha hb ?_ ?_ ?_ ?_ h.2 <;> norm_num [val] <;> linarith

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.covered
