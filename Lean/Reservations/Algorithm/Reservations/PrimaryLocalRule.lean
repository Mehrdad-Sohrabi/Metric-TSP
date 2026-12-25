import Reservations.PrimaryLocalFrequency
import Reservations.PaperRuleThree
/-!
# Rule 2 at a high double residual (§13)
In the certified forms, any second summand for the upper donor
would be a mark or a sum of two slots. This prevents a representation.
A negative opposite slot then receives the entire triple increase.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} (P : ResidualPair D (row q))
    (lt : D.ht P.k < D.ht q.i) (hh : D.Distinct)

private theorem dup (x y : A) : x = y + y + x := by rw [double_zero,zero_add]

include hh in
theorem cert_off (t : Shape) (ok : t.cert = true)
    (eq : D.mark q.i = value P t) : D.Nonslot (D.mark q.i + row q) := by
  have two (i j : J) (b c : Bool) : D.Nonslot (D.value i b + D.value j c) :=
    fun k e => slot_add_slot_ne hh _ _ k _ _ e
  rw [eq]
  conv => arg -1; rhs; rw [P.left]
  cases t <;> try contradiction
  all_goals simp only [value, Shape.form]
  · convert two P.k P.t (!P.d) (!P.e) using 1
    rw [← D.mark_partner,← D.mark_partner,P.owner]
    ac_rfl
  · convert two P.k P.z P.d (!P.f) using 1
    rw [←D.mark_partner]
    refine Eq.trans ?_ (dup _ (D.value P.t P.e)).symm
    ac_rfl
  · convert hh.sep P.k using 1
    rw [P.owner]
    refine Eq.trans ?_ (dup _ (D.value P.k P.d)).symm
    ac_rfl
  · convert hh.sep P.t using 1
    refine Eq.trans ?_ (dup _ (D.value P.t P.e + D.value P.k P.d)).symm
    ac_rfl
  · convert two P.t P.z (!P.e) P.f using 1
    rw [← D.mark_partner]
    refine Eq.trans ?_ (dup _ (D.value P.k P.d)).symm
    ac_rfl
  · convert hh.sep P.z using 1
    refine Eq.trans ?_ (dup _ (D.value P.t P.e + D.value P.k P.d)).symm
    ac_rfl
  · convert two P.t P.z P.e (!P.f) using 1
    rw [← D.mark_partner]
    refine Eq.trans ?_ (dup _ (D.value P.k P.d)).symm
    ac_rfl
  · convert two P.t P.z (!P.e) (!P.f) using 1
    rw [←D.mark_partner,←D.mark_partner]
    refine Eq.trans ?_ (dup _ (D.value P.k P.d)).symm
    ac_rfl

include lt in
theorem upper_top : D.Top (D.ht q.i) (D.mark q.k) := by
  have h : D.mark q.k = D.value q.i q.b + row q := by
    rw [row,add_comm,add_assoc,double_zero,add_zero]
  rw [h]
  exact top_add_below (D.top _ _) (fun l hl => P.top.1 _ (lt.trans_le hl))

include lt hh in
theorem certified (t : Shape) (ok : t.cert = true)
    (eq : D.mark q.i = value P t) : ¬D.Represented (D.mark q.k) := by
  intro h
  obtain ⟨p,hp,_⟩ := single_partner (upper_top P lt) h (row_off q)
  have e := mark_row q hp
  have ex : D.mark q.i + row q = D.value p.i p.b := by
    rw [e,←add_assoc,double_zero,zero_add]
  exact cert_off P hh t ok eq _ _ ex

theorem neg_pays {Z : D.Family} {x : Mask A} {s : J → Bool} {B : RowPair D (row q)}
    (hi : D.ht B.u < D.ht q.i) (ev : openTriple Z q B.u B.t B.a B.b x s)
    (un : ¬D.Represented (D.mark q.k)) (np : s q.k = q.c)
    (act : x (D.mark q.i) = 0) (na : s q.i ≠ q.b) : False := by
  obtain ⟨upper,hu,ht,sign,off,_⟩ := ev
  have ne : s q.k ≠ !q.c := by rw [np];cases q.c <;> decide
  apply off
  refine .inr ⟨ne,no_code un,.inr ?_⟩
  refine ⟨upper,q.i,B.u,B.t,q.b,B.a,B.b,D.ht_ne hi,D.ht_ne (B.lt.trans hi),
    D.ht_ne B.lt,?_,act,hu,ht,?_⟩
  · rw [←B.eq,row,add_comm,add_assoc,double_zero,add_zero]
  unfold evenSigns at sign
  simpa only [ne,na,decide_false] using sign

#print axioms certified
#print axioms neg_pays
end Reservations.Selection.System.Transfer.UpperPanel
