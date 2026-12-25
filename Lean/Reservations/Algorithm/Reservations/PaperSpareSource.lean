import Reservations.PaperSpareMass

/-!
# Both source targets of record 1612

On C the extra triple is disjoint from the full lower payment.
On B it is used only on the negative orientation of w. The positive
orientation still gives the upper half payment outside the full
regime. The three contributions give the required 368 and 96.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ResidualPair
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}
    (P : ResidualPair D (row q))

theorem spare_C (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (ht : TrianglesNeed w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i)) (rel : D.mark q.i = P.form .UHK)
    (hα : (w.numbers j).α ≤ 368) (b C : Bool) : cSide w q b C := by
  obtain ⟨lt,nt,nz⟩ := P.record_geometry hh pk rel
  let S := P.firstShort lt
  let Y : Draw J A := fun x s => ind (S.cover x) + P.spare x s
  have read : D.Readable (D.ht q.i) Y := (S.read pk).comp₂ (P.spare_read top) (fun a c => a+c)
  have blind : ∀ x s, Y x (flip p.i s) = Y x s := by
    intro x s
    unfold Y
    rw [P.spare_blind lt nt nz]
  have pay : OffersPartner w q p true Y := by
    intro x s a on n
    unfold Y
    by_cases r : S.cover x
    · rw [P.spare_disjoint lt x s r,ind_oneP r,add_zero]
      exact S.plain_full reg hh Z w hw hfr pk no (.inl rfl) a r
    rw [ind_zeroP r,zero_add]
    exact P.spare_offer reg hh Z w hw ht pk no rel true x s a on n
  have sum : PartnerAmount q p true Y =
      PartnerAmount q p true (fun x _ => ind (S.cover x)) + PartnerAmount q p true P.spare := by
    unfold Y PartnerAmount
    simp only [mul_add,D.mean_add]
  have e := partner_base_C reg hh Z w q hpc top p pk hp _ read blind pay b C
  rw [sum,P.spare_mass reg hh pk rel] at e
  unfold cSide Totals.takeC
  linarith only [e,S.amount_C reg hh pk,hα]

theorem spare_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (ht : TrianglesNeed w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i)) (rel : D.mark q.i = P.form .UHK)
    (hβ : (w.numbers j).β ≤ 96) (b C : Bool) : bSide w q b C := by
  obtain ⟨lt,nt,nz⟩ := P.record_geometry hh pk rel
  let S := P.firstShort lt
  have pi := p.earlier
  rw [pk] at pi
  have pj := D.ht_ne (pi.trans (q.earlier.trans q.below))
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event 33
  let W := miss (D.mark p.i)
  have pay := P.spare_offer reg hh Z w hw ht pk no rel false
  have step (x : Mask A) (s : J → Bool) :
      2 * (E x s * ind (S.cover x)) +
      1/2 * (E x s * W x - E x s * (ind (S.cover x) * W x)) +
      E x s * (W x * P.spare x s) ≤ X x s + X x (flip p.i s) := by
    have nn := add_nonneg (jb_nonnegative Z w q x s) (jb_nonnegative Z w q x (flip p.i s))
    by_cases a : ((Profile.single q).item x s).key = 33
    · have a' := jb_flip q pi x s a
      simp only [show E x s = 1 from ind_oneP a,one_mul]
      by_cases y : S.cover x
      · rw [P.spare_disjoint lt x s y,ind_oneP y,one_mul,sub_self,mul_zero,mul_zero,add_zero,add_zero,mul_one]
        exact (show (2:ℝ) ≤ 1+1 by norm_num).trans
          (add_le_add (S.plain_full reg hh Z w hw hfr pk no (.inr rfl) a y)
            (S.plain_full reg hh Z w hw hfr pk no (.inr rfl) a' y))
      rw [ind_zeroP y,zero_mul,sub_zero,mul_zero,zero_add]
      by_cases on : x (D.mark p.i) = 0
      · rw [show W x = 1 from ind_oneP on,mul_one,one_mul]
        by_cases pos : s p.i = p.b
        · have ng : flip p.i s p.i ≠ p.b := by simp [flip,pos]
          have l : P.spare x s ≤ X x (flip p.i s) :=
            (P.spare_blind lt nt nz x s).symm.le.trans (pay _ _ a' on ng)
          exact add_le_add (partner_B_pay Z w q p pk hp x s a on pos) l
        have pos' : flip p.i s p.i = p.b := by simpa only [flip,↓reduceIte] using bool_shift _ _ pos
        rw [add_comm (X x s)]
        exact add_le_add (partner_B_pay Z w q p pk hp x _ a' on pos') (pay _ _ a on pos)
      rw [show W x = 0 from ind_zeroP on,mul_zero,zero_mul,add_zero]
      exact nn
    rw [show E x s = 0 from ind_zeroP a]
    simp only [mul_zero,zero_mul,sub_zero,add_zero]
    exact nn
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have read : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * (W x * P.spare x s)) :=
    (readable_mark (D:=D) q.i).comp₂ (((readable_mark (D:=D) p.i).mono pi.le).comp₂
      (P.spare_read top) (fun a c => ind (a=0) * c)) (fun a c => ind (a=0) * c)
  have main := D.stage_mono j b C false step
  rw [D.stage_add,D.stage_add,D.stage_mul,D.stage_mul,D.stage_sub,D.stage_add,
    stage_flip pj.symm b C false X] at main
  unfold E at main
  rw [stage_row_B reg hh q hpc lo (fun x s => W x * P.spare x s) read] at main
  unfold W X at main
  obtain ⟨a,c⟩ := S.stage_cover reg hh hpc top pk b C
  have ov : S.overlap = 1/32 := P.overlap_exact reg hh pk lt nt nz
  rw [ov] at c
  have m := (partner_mask_mean reg hh q hpc top p b C).2
  have g := P.spare_mass reg hh pk rel false
  simp only [PartnerAmount,Bool.false_eq_true,↓reduceIte] at g
  unfold bSide Totals.takeB
  linarith only [main,a,c,m,g,hβ]
end Reservations.Selection.System.Transfer.ResidualPair

#print axioms Reservations.Selection.System.Transfer.ResidualPair.spare_C
#print axioms Reservations.Selection.System.Transfer.ResidualPair.spare_B
