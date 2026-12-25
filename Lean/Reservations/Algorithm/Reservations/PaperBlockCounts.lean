import Reservations.PaperTwoBlocks

/-!
# Averaging the 66 and 132 deductions in §13

The two homogeneous equations are fresh for the common blocker.
The optional second deduction occurs on the disjoint partner.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

structure BlockData {j : J} (q : D.SinglePair j) (both : Bool) where
  t : J
  c : Bool
  below : D.ht t < D.ht q.i
  fresh : D.ht t ≤ D.height (D.mark q.i)
  upper : D.ht q.i ≤ D.height (D.mark q.k)
  high : ∀ ω, D.BlocksAt (M.tests ω) q.k t c
  low : both = true → ∀ ω, D.BlocksAt (M.tests ω) q.i t (!c)

theorem fixed_saving (hh : D.Distinct) (g : D.Regular) {j : J}
    (q : D.SinglePair j) {both : Bool} (B : M.BlockData q both) (ω : Ω) :
    16 * D.collapseR (D.paperRule (M.tests ω)) j +
      D.pickedR (D.paperRule (M.tests ω)) B.t B.c +
      (if both then D.pickedR (D.paperRule (M.tests ω)) B.t (!B.c) else 0) ≤ 1 := by
  let ok := D.paperRule (M.tests ω)
  let n := D.height (D.mark q.i)
  let m := D.height (D.mark q.k)
  have hn : D.Top n (D.mark q.i) := D.height_top g (hh.nz q.i)
  have hm : D.Top m (D.mark q.k) := D.height_top g (hh.nz q.k)
  have nh := D.lower_top hn (D.mark_lower q.i)
  have nm : n < m := nh.trans_le B.upper
  have nn := D.lower_top hn (D.mark_below q.i)
  have mn := D.lower_top hm (D.mark_below q.k)
  let free := fun x => samples J - D.massR ok x (D.value B.t B.c) -
    (if both then D.massR ok x (D.value B.t (!B.c)) else 0)
  have early : D.Earlier n free := by
    intro l hl x
    have pt : D.ht B.t ≤ l := B.fresh.trans hl
    unfold free
    have h₁ := D.earlier_massR ok B.t (D.top B.t B.c) l pt x
    have h₂ := D.earlier_massR ok B.t (D.top B.t (!B.c)) l pt x
    dsimp only at h₁ h₂
    rw [h₁,h₂]
  have early' : D.Earlier m (fun x => miss (D.mark q.i) x * free x) := by
    intro l hl x
    dsimp only
    rw [D.earlier_miss (D.mark_lower q.i) l (B.upper.trans hl),early l (nm.le.trans hl)]
  have E : D.E 0 (fun x => 4 * D.massR ok x (D.mark j)) ≤
      D.E 0 (fun x => miss (D.mark q.k) x * (miss (D.mark q.i) x * free x)) := by
    apply D.ev_mono 0 (fun _ => fair)
    exact D.blocks_pair (M.tests ω) (M.descent ω) q B.below (B.high ω) both (fun h => B.low h ω)
  rw [D.E_mul,D.fair_draw hm mn early',D.fair_draw hn nn early] at E
  have top := D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have hS := samples_pos (J := J)
  unfold collapseR lossR pickedR
  rw [D.fair_draw top (D.bound q.k) (D.earlier_massR _ q.k top)]
  unfold free ok at E
  cases both <;> simp only [Bool.false_eq_true,ite_false,ite_true,D.E_sub,D.E_const] at E ⊢ <;>
    field_simp <;> linarith only [E]

theorem block_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {j : J}
    (q : D.SinglePair j) {both : Bool} (B : M.BlockData q both) :
    M.loss j ≤ 1/16 - (if both then 132 else 66)/(4*16384*(Signed.T:ℝ)) := by
  have tot : 16 * M.loss j + M.picked B.t B.c +
      (if both then M.picked B.t (!B.c) else 0) ≤ 1 := by
    have e : (if both then M.picked B.t (!B.c) else 0) =
        ∑ ω, M.w ω * (if both then D.pickedR (D.paperRule (M.tests ω)) B.t (!B.c) else 0) := by
      cases both <;> simp [picked]
    rw [e,loss,picked,mul_sum,← sum_add_distrib,← sum_add_distrib]
    calc
      _ ≤ ∑ ω, M.w ω := by
        apply sum_le_sum
        intro ω _
        linarith only [mul_le_mul_of_nonneg_left (M.fixed_saving hh g q B ω) (M.nonnegative ω)]
      _ = 1 := M.unit
  have lo : 15/128 ≤ M.picked B.t B.c := M.accepted hh g S B.t B.c
  have hi : 15/128 ≤ M.picked B.t (!B.c) := M.accepted hh g S B.t (!B.c)
  cases both <;> norm_num [Signed.T] at tot ⊢ <;> linarith only [tot,lo,hi]

end Reservations.Selection.System.SelectiveScan
