import Reservations.PaperLowStage
import Reservations.PaperLowRecord

/-!
# The unpaired lower slot strictly below the residual pivot

The slot owner differs from both residual indices. The two upper
mask bits C and J are independent of the lower plane except for
the single relation J=C+D₀. That relation gives the upper
representation through the partner of a.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j}

structure LowPanel (q : D.SinglePair j) where
  k : J
  t : J
  d : Bool
  e : Bool
  tk : D.ht t < D.ht k
  lk : D.ht q.i < D.ht k
  pair : row q = D.value k d + D.value t e
  unpaired : ¬paired q

theorem low_panel (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (lt : D.ht q.i < D.height (D.mark q.k)) (no : ¬paired q)
    (rep : D.Represented (row q)) : Nonempty (LowPanel q) := by
  obtain ⟨k,t,d,e,tk,pair⟩ := rep
  have ht : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) lt)
  rw [D.unique_top ht (D.repr_top _ _ tk pair)] at lt
  exact ⟨⟨k,t,d,e,tk,lt,pair,no⟩⟩

namespace LowPanel
variable (S : LowPanel q)

theorem high : D.mark q.k =
    D.value S.k S.d + (D.value S.t S.e + D.value q.i q.b) := by
  rw [←add_assoc,←S.pair]
  exact (cancel_right (show row q = D.mark q.k + D.value q.i q.b from rfl)).symm

theorem top : D.Top (D.ht S.k) (D.mark q.k) := by
  rw [S.high]
  exact top_add_below (D.top _ _) (D.below_add (below_of_top_lt (D.top _ _) S.tk)
    (below_of_top_lt (D.top _ _) S.lk))

theorem ki : D.ht S.k < D.ht q.k := D.lower_top S.top (D.mark_lower _)

theorem off (hh : D.Distinct) :
    D.Nonslot (D.mark q.k + D.value S.k S.d) := by
  rw [cancel_left S.high]
  exact fun i b => slot_add_slot_ne hh _ _ i _ _ b

theorem distinct (hh : D.Distinct) : S.t ≠ q.i := by
  intro eq
  have h := S.high
  rw [eq] at h
  by_cases b : S.e = q.b
  · rw [b,double_zero,add_zero] at h
    exact hh.sep _ _ _ h
  have e : S.e = !q.b := by cases g : S.e <;> cases f : q.b <;> simp_all
  rw [e,add_comm (D.value q.i _),D.partner] at h
  exact S.unpaired ⟨S.k,S.d,cancel_right h⟩

def exceptional : Prop := D.value S.t S.e + D.mark S.k = D.mark q.i

theorem complement : D.mark q.k = D.value S.k (!S.d) +
    (D.value S.t S.e + D.mark S.k + D.value q.i q.b) := by
  rw [S.high,←D.mark_partner S.k S.d]
  calc
    _ = (D.value S.k S.d + (D.value S.t S.e + D.value q.i q.b)) +
        (D.mark S.k + D.mark S.k) := by rw [double_zero,add_zero]
    _ = _ := by abel


theorem exceptional_repr (e : S.exceptional) : D.mark q.k =
    D.value S.k (!S.d) + D.value q.i (!q.b) := by
  rw [S.complement,show D.value S.t S.e + D.mark S.k = D.mark q.i from e,
    add_comm (D.mark q.i),D.mark_partner]

theorem fresh (hh : D.Distinct) (ne : ¬S.exceptional) :
    D.Fresh ![D.value q.i q.b,D.mark q.i,D.value S.t S.e,D.mark S.k] := by
  have slots (b : Bool) : D.value S.t S.e ≠ D.value q.i b :=
    fun e => S.distinct hh (D.slot_unique hh e).1
  have marks : D.mark S.k ≠ D.mark q.i :=
    fun e => D.ht_ne S.lk (hh.inj e)
  have sum : D.value S.t S.e + D.mark S.k ≠ 0 :=
    fun e => hh.sep _ _ _ (add_left_cancel (e.trans (double_zero _).symm))
  have ua : D.value S.t S.e + D.mark S.k ≠ D.value q.i q.b := by
    intro h
    have v := S.complement
    rw [h,double_zero,add_zero] at v
    exact hh.sep _ _ _ v
  have ua' : D.value S.t S.e + D.mark S.k ≠ D.value q.i (!q.b) := by
    intro h
    have v := S.complement
    rw [h,add_comm (D.value q.i _),D.partner] at v
    exact S.unpaired ⟨_,_,cancel_right v⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : x 2 • D.value S.t S.e + x 3 • D.mark S.k =
        x 0 • D.value q.i q.b + x 1 • D.mark q.i := by
      apply add_left_cancel (a:=x 0 • D.value q.i q.b + x 1 • D.mark q.i)
      rw [double_zero]
      simpa [combination,Fin.sum_univ_succ,add_assoc] using hx
    unfold exceptional at ne
    rcases binary (x 0) with a|a <;> rcases binary (x 1) with b|b <;>
      rcases binary (x 2) with c|c <;> rcases binary (x 3) with d|d <;>
      simp only [a,b,c,d,zero_smul,one_smul,add_zero,zero_add,D.mark_partner] at h
    · funext i;fin_cases i <;> assumption
    · exact (hh.nz _ h).elim
    · exact (D.value_nonzero _ _ h).elim
    · exact (sum h).elim
    · exact (hh.nz _ h.symm).elim
    · exact (marks h).elim
    · exact (hh.sep _ _ _ h.symm).elim
    · exact (ne h).elim
    · exact (D.value_nonzero _ _ h.symm).elim
    · exact (hh.sep _ _ _ h).elim
    · exact (slots _ h).elim
    · exact (ua h).elim
    · exact (D.value_nonzero _ _ h.symm).elim
    · exact (hh.sep _ _ _ h).elim
    · exact (slots _ h).elim
    exact (ua' h).elim
  intro i
  fin_cases i
  · exact D.value_below _ _
  · exact D.mark_below _
  · exact D.value_below _ _
  exact D.mark_below _

end LowPanel
end Reservations.Selection.System.Transfer
