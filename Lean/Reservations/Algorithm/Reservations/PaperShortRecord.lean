import Reservations.PaperShortRepair
import Reservations.PaperShortMatch

/-!
# The geometric record at 1612+352+52

The record pins the lower donor mark to U+H+K after exchanging
the two representations when necessary. The witness w is then c′+K,
so it has a different owner from both lower witnesses. The extra
B and C payment will use the active one of those two witnesses.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {r : A} {q : D.SinglePair j} {p : D.SinglePair q.k}

def ShortRecord (q : D.SinglePair j) (raw : ℕ) : Prop :=
  raw = 2016 → ∃ P : ResidualPair D (row q),
    D.mark q.i = P.form .UHK ∨ D.mark q.i = P.form .UJHK

namespace ResidualPair

def swap (P : ResidualPair D r) : ResidualPair D r :=
  ⟨P.k,P.z,P.t,!P.d,P.f,P.e,P.zk,P.tk,P.right,by simpa using P.left⟩

theorem swap_form (P : ResidualPair D r) : P.swap.form .UHK = P.form .UJHK := by
  change D.value P.k (!P.d) + D.mark P.z + D.mark P.t =
    D.value P.k P.d + (D.value P.t P.e + D.value P.z P.f) + D.mark P.t + D.mark P.z
  rw [←P.owner,D.mark_partner P.k P.d,add_right_comm]

end ResidualPair

theorem ShortRecord.orient {raw : ℕ} (h : ShortRecord q raw) (eq : raw = 2016) :
    ∃ P : ResidualPair D (row q), D.mark q.i = P.form .UHK := by
  obtain ⟨P,e|e⟩ := h eq
  · exact ⟨P,e⟩
  exact ⟨P.swap,e.trans P.swap_form.symm⟩

namespace ResidualPair
variable (P : ResidualPair D (row q))

theorem record_slot (pk : p.k = q.i) (rel : D.mark q.i = P.form .UHK) :
    D.value p.i p.b = D.value P.t (!P.e) + D.mark P.z := by
  have h : D.mark q.i = D.value P.k P.d + D.mark P.t + D.mark P.z := rel
  calc
    D.value p.i p.b = D.mark q.i + row q := by rw [partner_sum q pk,add_assoc,double_zero,add_zero]
    _ = (D.value P.k P.d + D.mark P.t + D.mark P.z) +
        (D.value P.k P.d + D.value P.t P.e) := congrArg₂ (· + ·) h P.left
    _ = D.value P.k P.d + D.value P.k P.d +
        (D.value P.t P.e + D.mark P.t + D.mark P.z) := by abel
    _ = _ := by rw [double_zero,zero_add,D.mark_partner]

theorem record_geometry (hh : D.Distinct) (pk : p.k = q.i)
    (rel : D.mark q.i = P.form .UHK) :
    D.ht p.i < D.ht P.k ∧ p.i ≠ P.t ∧ p.i ≠ P.z := by
  have eq := P.record_slot pk rel
  have below : D.Below (D.ht P.k) (D.value p.i p.b) := by
    rw [eq]
    exact D.below_add (below_of_top_lt (D.top _ _) P.tk)
      (fun l hl => D.mark_lower _ l (P.zk.le.trans hl))
  have lt := D.lower_top (D.top _ _) below
  refine ⟨lt,?_,?_⟩
  · intro he
    have bit : p.b ≠ P.e := fun h => (P.firstShort lt).slots_ne hh pk
      (by change D.value p.i p.b = D.value P.t P.e;rw [h,he])
    have e := cancel_left eq
    rw [he,bool_neP bit,double_zero] at e
    exact hh.nz _ e.symm
  intro he
  have bit : p.b ≠ P.f := fun h => (P.secondShort lt).slots_ne hh pk
    (by change D.value p.i p.b = D.value P.z P.f;rw [h,he])
  have e := cancel_right eq
  rw [he,bool_neP bit,D.mark_partner,Bool.not_not] at e
  exact P.distinct hh (D.slot_unique hh e).1.symm

/-- Complementary mask state to the full lower regime. -/
def opposite (x : Mask A) : Prop := x (D.mark P.k) = 0 ∧ x (D.value P.k P.d) = 1

theorem exactly_one (rel : D.mark q.i = P.form .UHK)
    (x : Mask A) (a : x (D.mark q.i) = 0) (u : x (D.value P.k P.d) = 1) :
    x (D.mark P.t) = 0 ∨ x (D.mark P.z) = 0 := by
  have eq : D.mark q.i = D.value P.k P.d + D.mark P.t + D.mark P.z := rel
  rw [eq,map_add,map_add,u] at a
  rcases binary (x (D.mark P.t)) with ht|ht
  · exact .inl ht
  rw [ht,double_zero,zero_add] at a
  exact .inr a

end ResidualPair
end Reservations.Selection.System.Transfer
