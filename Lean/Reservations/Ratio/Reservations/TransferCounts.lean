import Reservations.PaperRawCounts
import Reservations.TransferDonors

/-!
# The designation and collapse counts of the donor table

The two upper bounds concern the descending projection.  The first
mask enters only through the two source targets α and β.  In particular
the exceptional changes to those two targets have no effect on the
incidence and deletion checks.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity SelectiveScan Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (q : D.SinglePair j)

/-- The row r in §13. -/
def row : A := D.mark q.k + D.value q.i q.b

/-- The rows of the two marks add to a slot. -/
def paired : Prop := ∃ t f, D.mark q.k + D.mark q.i = D.value t f

/-- The actual P incidence used in the 105 column. -/
def incidence : Prop :=
  ∃ l, D.mark l = D.value q.k (!q.c) + (D.mark q.k + D.mark q.i)

/-- Entries in the first table of "Local events and budgets at type 1". -/
def designation : ℝ :=
  if D.height (D.mark q.k) < D.ht q.i then
    if D.Represented (D.mark q.k) then
      if paired q then
        if D.Represented (D.mark q.i) then
          if D.height (D.mark q.k) ≠ D.height (D.mark q.i) ∨ incidence q then 105 else 70
        else 176
      else 0
    else 211
  else if D.Represented (D.mark q.k) then
    if D.ht q.i < D.height (D.mark q.k) ∧ D.Represented (row q) then 202 else 158
  else 369

theorem designation_range : 0 ≤ designation q ∧ designation q ≤ 369 := by
  unfold designation
  split_ifs <;> norm_num

theorem low_count (low : D.ht q.i ≤ D.height (D.mark q.k)) {e : ℝ}
    (h : e ≤ designation q) : D.LowCountP q e := by
  rw [designation,ite_eq_right low.not_gt] at h
  split at h
  · split at h
    · rename_i hk; exact .inr (.inr ⟨hk.1,hk.2,h⟩)
    · exact .inl h
  · exact .inr (.inl ⟨by assumption,h⟩)

theorem unrep_count (high : D.height (D.mark q.k) < D.ht q.i)
    (no : ¬D.Represented (D.mark q.k)) : designation q ≤ 211 := by
  simp only [designation,high,no,ite_true,ite_false,le_refl]

theorem categoryOne_count (high : D.height (D.mark q.k) < D.ht q.i)
    (yes : D.Represented (D.mark q.k)) (no : ¬D.Represented (D.mark q.i)) :
    designation q ≤ 176 := by
  simp only [designation,high,no,yes,ite_true,ite_false]
  split <;> norm_num

theorem high_count (high : D.height (D.mark q.k) < D.ht q.i)
    (yes : D.Represented (D.mark q.k)) (lo : D.Represented (D.mark q.i))
    {e : ℝ} (h : e ≤ designation q) (pos : 0 < e) :
    paired q ∧ (e ≤ 70 ∨ (e ≤ 105 ∧
      (D.height (D.mark q.k) ≠ D.height (D.mark q.i) ∨ incidence q))) := by
  simp only [designation,high,lo,yes,ite_true] at h
  split at h
  · refine ⟨by assumption,?_⟩
    split at h
    · exact .inr ⟨h,by assumption⟩
    · exact .inl h
  exact (pos.not_ge h).elim

/-- The two source parameters are bounded in every row of the table. -/
structure Sources where
  α : ℝ
  β : ℝ
  alpha : 0 ≤ α ∧ α ≤ 448
  beta : 0 ≤ β ∧ β ≤ 128

def balance (a : Sources) (τ e : ℝ) (ht : 0 ≤ τ ∧ τ ≤ 200)
    (he : 0 ≤ e ∧ e ≤ 369) : Totals where
  α := a.α
  β := a.β
  τ := τ
  ρ := 443 + τ - e
  e := e
  alpha := a.alpha
  beta := a.beta
  tau := ht
  rho := by constructor <;> linarith
  combine := by linarith

/-- Both prices of §13, including the cancellation of τ for B. -/
theorem balance_refill (a : Sources) (τ e : ℝ) (ht : 0 ≤ τ ∧ τ ≤ 200)
    (he : 0 ≤ e ∧ e ≤ 369) (C : Bool) :
    (balance a τ e ht he).refill C =
      (if C then 2555 + 2*τ + a.α + 2*a.β - e else 1669 + a.α + 2*a.β + e)/16384 := by
  cases C <;> norm_num [balance,Totals.refill] <;> ring

def blank : Totals :=
  balance ⟨0,0,by norm_num,by norm_num⟩ 0 0 (by norm_num) (by norm_num)

/-- A table with the geometric deletion case witnessed for each single entry. -/
structure Entry (q : D.SinglePair j) where
  source : Sources
  τ : ℝ
  range : 0 ≤ τ ∧ τ ≤ 200
  deletion : LossCount q τ

def Entry.asTotals {q : D.SinglePair j} (a : Entry q) : Totals :=
  balance a.source a.τ (designation q) a.range (designation_range q)

variable {Z : D.Family}
abbrev Entries (D : System I J A) := ∀ j (q : D.SinglePair j), Entry q

def numberOf (a : Entries D) : D.Profile j → Totals
  | .single q => (a j q).asTotals
  | _ => blank

def numbers (Z : D.Family) (a : Entries D) (j : J) : Totals := numberOf a (Z j)

theorem numbers_single (a : Entries D) (hz : Z j = .single q) :
    numbers Z a j = (a j q).asTotals := by rw [numbers,hz];rfl

theorem extra_le (a : Entries D) (hz : Z j = .single q) :
    SelectiveScan.extra D (numbers Z a) j ≤ designation q := by
  rw [SelectiveScan.extra,numbers_single q a hz]
  split
  · exact (designation_range q).1
  exact le_rfl

theorem raw (Z : D.Family) (a : Entries D) : RawCounts Z (numbers Z a) where
  loss j q hz _ := by rw [numbers_single q a hz];exact (a j q).deletion
  low j q hz hl := low_count q hl (extra_le q a hz)
  unrep j q hz hl hu := (extra_le q a hz).trans (unrep_count q hl hu)
  categoryOne j q hz hl hr hu := (extra_le q a hz).trans (categoryOne_count q hl hr hu)
  high j q hz hl hr hlo := high_count q hl hr hlo (extra_le q a hz)
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.raw
