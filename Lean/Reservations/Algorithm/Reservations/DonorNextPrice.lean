import Reservations.DonorNextCompatible
import Reservations.IsoTodayPort

/-! # §13. Returning the unique P bonus to the incidence price -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


/-- The nominal vertex term before applying the 48 or 64 source bonus. -/
def base (p : D.SinglePair j) (n : ℕ) : ℝ :=
  n - debit p - (if category p = 1 then 320
    else (sourceTarget p n).α + 2 * (sourceTarget p n).β)

def Affordable (p : D.SinglePair j) (n : ℕ) (r : Score.Record) : Prop :=
  base p n + TwoFlows.rho p ≤ r.cost.one ∧ 2 * base p n ≤ r.cost.two

theorem Affordable.price {n w : ℕ} {r : Score.Record} (h : Affordable p n r)
    (hw : Score.validWeight w) {c : ℕ} (bound : 2112 - TwoFlows.allowance p n + c ≤ base p n) :
    residualPrice p n w + w * (c:ℝ) ≤ (r.cost.atWeight w:ℝ) := by
  unfold Score.validWeight at hw
  rcases (show w = 1 ∨ w = 2 by omega) with rfl|rfl
  · norm_num [residualPrice,Pair.atWeight]
    linarith only [h.1,bound]
  norm_num [residualPrice,Pair.atWeight]
  linarith only [h.2,bound]

theorem source_one (one : category p = 1) (n : ℕ) :
    2112 - TwoFlows.allowance p n +
      (if oppositeQ p 5 then 64 else if oppositeQ p 1 ∧ ¬D.Represented (D.mark p.k)
        then 48 else (0:ℝ)) = base p n := by
  obtain ⟨rep,hi,no⟩ := CategoryOne.cat_one one
  simp only [base,TwoFlows.allowance,one,sourceTarget,rep,hi,hi.not_gt,no,not_true_eq_false,↓reduceIte]
  split_ifs <;> norm_num [targets] <;> ring

theorem basic (p : D.SinglePair j) (n : ℕ) : 2112 - TwoFlows.allowance p n ≤ base p n := by
  by_cases one : category p = 1
  · rw [←source_one one]
    exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
  rw [base,ite_eq_right one,TwoFlows.allowance]
  linarith

variable {v u : Port}

theorem Edge.paid (a : Edge p q i b) (hh : D.Distinct)
    (hp : Z j = .single p) (hq : D.Represented (row q))
    (h : Matches p i q.i v) (g : Matches q i p.i u) (n : ℕ) :
    2112 - TwoFlows.allowance p n + (v.credit (column Z j) u:ℝ) ≤ base p n := by
  unfold Port.credit
  split
  next claim =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at claim
    have pe := h.p_eq (by
      have e := claim.1.1.1.1
      cases r : v.role <;> rw [r] at e <;> first | rfl | contradiction)
    have cat := h.cat.symm.trans claim.1.1.2
    have eligible := a.oppositeQ_of_edge hh pe hq
    rw [←source_one cat,g.cat]
    split
    next hi =>
      rw [ite_eq_left ((beq_iff_eq.mp hi) ▸ eligible : oppositeQ p 5)]
      norm_num
    split
    next hit =>
      have eq : category q = 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
      have upper : ¬D.Represented (D.mark p.k) := by
        intro yes
        rw [show column Z j = true from by simp [column,hp,yes]] at hit
        simp at hit
      have bonus : oppositeQ p 1 ∧ ¬D.Represented (D.mark p.k) := ⟨eq ▸ eligible,upper⟩
      rw [ite_eq_left bonus]
      split <;> norm_num
    split_ifs <;> norm_num
  simpa using basic p n

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Edge.paid
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Affordable.price
