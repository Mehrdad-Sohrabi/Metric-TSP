import Reservations.PortLowDouble
import Reservations.PortLowHalf

/-! # §13. Pricing the joint charge on the path without changing either flow

The paired lower price is independent of the preliminary count. Any
unused part of the new allowance is returned to the same owner's two
states. Thus the two enlarged rooms are exactly the original ones.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Finset Parity Classical UpperPanel FixedShares
open Isolated (revise counted)
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j k : J} {Z : D.Family} {q : D.SinglePair j} {raw : J → ℕ}
  (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)

def lowPair (q : D.SinglePair j) := D.ht q.i < D.height (D.mark q.k) ∧ paired q

def boundAt (q : D.SinglePair j) : ℕ :=
  if twice D (row q) then 1728 else if ∃ y, D.mark y = row q then 1792 else 512

def changeAt (Z : D.Family) (raw : J → ℕ) (j : J) :=
  match Z j with
  | .single q => if lowPair q then boundAt q else raw j
  | _ => raw j

theorem price_fixed (h : lowPair q) (r : D.Represented (row q)) (n : ℕ) :
    sourceTarget q n = targets 192 128 := by
  simp only [sourceTarget,r,h.1,h.2,not_true_eq_false,↓reduceIte]

theorem budget_floor (h : lowPair q) (r : D.Represented (row q)) (n : ℕ) (C : Bool) :
    (boundAt q:ℝ) ≤ price q n C := by
  have a : boundAt q ≤ 1792 := by unfold boundAt;split_ifs <;> decide
  have b : (boundAt q:ℝ) ≤ 1792 := by exact_mod_cast a
  have u := designation_range q
  have v := debit_range q
  unfold price
  rw [price_fixed h r]
  cases C <;> norm_num [targets] <;> linarith only [u.1,u.2,v.1,b]

include reg hh in
theorem low_rep (h : lowPair q) : D.Represented (row q) := by
  obtain ⟨M,d,e⟩ := h.2
  have lt := h.1.trans_eq (OnePaired.low_top reg hh h.1 e).symm
  exact ⟨M,q.i,d,!q.b,lt,(Third.eq_pair q e).trans (add_comm _ _)⟩

include reg hh hz
theorem low_bound (h : lowPair q) : counted D j (unionAt Z q) ≤ (boundAt q : ℝ) := by
  unfold boundAt
  split
  next tw => exact_mod_cast Doubled.double_bound reg hh hz tw h.1 h.2
  next once =>
    obtain ⟨M,d,e⟩ := h.2
    split
    · exact_mod_cast single_bound reg hh hz h.1 e once
    next off => exact_mod_cast single_unowned reg hh hz h.1 e once off

theorem change_eq (h : lowPair q) (raw : J → ℕ) :
    Isolated.revise Z (changeAt Z raw) j = boundAt q := by
  rw [Isolated.revise_off _ hz (fun w => h.1.asymm w.1)]
  simp [changeAt,hz,h]

theorem room_eq (hp : ¬ D.pairedChild j) (sel : Pick Z q (raw j)) (path : representedPath D j)
    (C : Bool) :
    FixedShares.enlarged Z (Isolated.revise Z (changeAt Z raw)) j C = FixedShares.enlarged Z (Isolated.revise Z raw) j C := by
  by_cases h : lowPair q
  swap
  · simp only [FixedShares.enlarged,FixedShares.surplus,TwoFlows.reserved,local_single _ q hz,hz,
      Isolated.revise,changeAt,ite_eq_right h]
  have r := low_rep reg hh h
  have sub : preCount Z q ≤ (boundAt q:ℝ) := by
    apply le_trans _ (low_bound reg hh hz h)
    apply EmptyRow.counted_mono
    exact fun _ _ v => .inl v
  have l : raw j ≤ boundAt q := by
    rw [sel.tight (.inr ⟨h.2,h.1⟩)]
    exact Nat.ceil_le.mpr (remaining_pre.trans sub)
  have a : (raw j:ℝ) ≤ boundAt q := by exact_mod_cast l
  have act := (remaining_upper reg hh q hz hp r).trans sel.count
  have ub := budget_floor h r (boundAt q) C
  have eq : price q (raw j) C = price q (boundAt q) C := by
    unfold price
    rw [price_fixed h r,price_fixed h r]
  simp only [FixedShares.enlarged,TwoFlows.reserved,FixedShares.surplus,hz,path,↓reduceIte,
    local_single _ q hz,change_eq reg hh hz h,Isolated.revise_off raw hz (fun w => h.1.asymm w.1),
    firstCount,r,eq,max_eq_right (sub_nonneg.mpr ub),max_eq_right (sub_nonneg.mpr act),
    max_eq_right (sub_nonneg.mpr (act.trans a)),max_eq_right (sub_nonneg.mpr (a.trans ub))]
  ring

end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.room_eq
