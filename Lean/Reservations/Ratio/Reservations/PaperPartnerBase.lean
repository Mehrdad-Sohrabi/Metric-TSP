import Reservations.PaperPartnerPay

/-!
# Pairing the negative-witness panel with its other orientation

On J_C the upper source covers both signs for an inactive witness,
and the positive sign for an active one. On J_B the latter sign
gives half. A second source may be counted on the negative sign of
an active witness without any independence between the two panels.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1900000

theorem bool_shift (b a : Bool) : b ≠ a → (!b) = a := by
  cases a <;> cases b <;> decide

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

def PartnerAmount (q : D.SinglePair j) (p : D.SinglePair q.k) (isC : Bool) (Y : Draw J A) :=
  D.mean (fun x s => (if isC then miss (row q) x else 1 - miss (row q) x) *
    (miss (D.mark q.i) x * (miss (D.mark p.i) x * Y x s)))

def OffersPartner {Z : D.Family} (w : OwnerPlan Z) (q : D.SinglePair j)
    (p : D.SinglePair q.k) (isC : Bool) (Y : Draw J A) : Prop :=
  ∀ x s, ((Profile.single q).item x s).key = (if isC then 55 else 33) →
    x (D.mark p.i) = 0 → s p.i ≠ p.b →
    Y x s ≤ panelExcess (Profile.single q) (if isC then 55 else 33)
      (w.src j q.k q.c) (w.src j q.i q.b) x s

theorem partner_base_C (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (Y : Draw J A) (hy : D.Readable (D.ht q.i) Y) (blind : ∀ x s, Y x (flip p.i s) = Y x s)
    (lower : OffersPartner w q p true Y) (b C : Bool) :
    3/64 + (1/8) * PartnerAmount q p true Y ≤
      2 * D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have pi := p.earlier
  rw [pk] at pi
  have pj := D.ht_ne (pi.trans (q.earlier.trans q.below))
  let X := panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event 55
  let W := miss (D.mark p.i)
  have step (x : Mask A) (s : J → Bool) :
      (2 * E x s - E x s * W x) + E x s * (W x * Y x s) ≤ X x s + X x (flip p.i s) := by
    by_cases a : ((Profile.single q).item x s).key = 55
    · have a' := jc_flip q pi x s a
      have pay := partner_C_pay Z w q p pk hp x
      rw [show E x s = 1 from ind_oneP a,one_mul,one_mul]
      by_cases on : x (D.mark p.i) = 0
      · rw [show W x = 1 from ind_oneP on,one_mul]
        norm_num
        by_cases pos : s p.i = p.b
        · have n : flip p.i s p.i ≠ p.b := by simp [flip,pos]
          have l : Y x s ≤ X x (flip p.i s) := (blind x s).symm.le.trans (lower _ _ a' on n)
          exact add_le_add (pay _ a (.inr pos)) l
        have pos' : flip p.i s p.i = p.b := by simpa only [flip,↓reduceIte] using bool_shift _ _ pos
        rw [add_comm (X x s)]
        exact add_le_add (pay _ a' (.inr pos')) (lower _ _ a on pos)
      rw [show W x = 0 from ind_zeroP on]
      norm_num
      exact (show (2:ℝ) ≤ 1+1 by norm_num).trans
        (add_le_add (pay _ a (.inl on)) (pay _ a' (.inl on)))
    rw [show E x s = 0 from ind_zeroP a]
    simp only [mul_zero,zero_mul,sub_zero,add_zero]
    have nn (t : J → Bool) : 0 ≤ X x t := mul_nonneg (ind_nonneg _) (le_min zero_le_one
      (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1))
    exact add_nonneg (nn _) (nn _)
  have rf : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * (W x * Y x s)) :=
    (readable_mark (D:=D) q.i).comp₂ (((readable_mark (D:=D) p.i).mono pi.le).comp₂ hy
      (fun a c => ind (a=0) * c)) (fun a c => ind (a=0) * c)
  have main := D.stage_mono j b C (!C) step
  rw [D.stage_add,D.stage_sub,D.stage_mul,D.stage_add,stage_flip pj.symm b C (!C) X] at main
  unfold E at main
  rw [stage_row_C reg hh q hpc (D.translate _ top q.b) (fun x s => W x * Y x s) rf] at main
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  have mask := (partner_mask_mean reg hh q hpc top p b C).1
  unfold X W at main
  simp only [PartnerAmount,↓reduceIte]
  linarith only [freq,mask,main]

theorem partner_base_B (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (Y : Draw J A) (hy : D.Readable (D.ht q.i) Y) (blind : ∀ x s, Y x (flip p.i s) = Y x s)
    (lower : OffersPartner w q p false Y) (b C : Bool) :
    1/128 + (1/8) * PartnerAmount q p false Y ≤
      2 * D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have pi := p.earlier
  rw [pk] at pi
  have pj := D.ht_ne (pi.trans (q.earlier.trans q.below))
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event 33
  let W := miss (D.mark p.i)
  have step (x : Mask A) (s : J → Bool) :
      1/2 * (E x s * W x) + E x s * (W x * Y x s) ≤ X x s + X x (flip p.i s) := by
    have nn := add_nonneg (jb_nonnegative Z w q x s) (jb_nonnegative Z w q x (flip p.i s))
    by_cases a : ((Profile.single q).item x s).key = 33
    · have a' := jb_flip q pi x s a
      have pay := partner_B_pay Z w q p pk hp x
      rw [show E x s = 1 from ind_oneP a,one_mul,one_mul]
      by_cases on : x (D.mark p.i) = 0
      · rw [show W x = 1 from ind_oneP on,one_mul,mul_one]
        by_cases pos : s p.i = p.b
        · have n : flip p.i s p.i ≠ p.b := by simp [flip,pos]
          have l : Y x s ≤ X x (flip p.i s) := (blind x s).symm.le.trans (lower _ _ a' on n)
          exact add_le_add (pay _ a on pos) l
        have pos' : flip p.i s p.i = p.b := by simpa only [flip,↓reduceIte] using bool_shift _ _ pos
        rw [add_comm (X x s)]
        exact add_le_add (pay _ a' on pos') (lower _ _ a on pos)
      rw [show W x = 0 from ind_zeroP on,zero_mul,mul_zero,add_zero]
      exact nn
    rw [show E x s = 0 from ind_zeroP a]
    simp only [mul_zero,zero_mul,add_zero]
    exact nn
  have rf : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * (W x * Y x s)) :=
    (readable_mark (D:=D) q.i).comp₂ (((readable_mark (D:=D) p.i).mono pi.le).comp₂ hy
      (fun a c => ind (a=0) * c)) (fun a c => ind (a=0) * c)
  have main := D.stage_mono j b C false step
  rw [D.stage_add,D.stage_mul,D.stage_add,stage_flip pj.symm b C false X] at main
  unfold E at main
  rw [stage_row_B reg hh q hpc (D.translate _ top q.b) (fun x s => W x * Y x s) rf] at main
  have mask := (partner_mask_mean reg hh q hpc top p b C).2
  unfold X W at main
  simp only [PartnerAmount,Bool.false_eq_true,↓reduceIte]
  linarith only [mask,main]

theorem partner_basic_B (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (hβ : (w.numbers j).β ≤ 32) (b C : Bool) : bSide w q b C := by
  have bound := partner_base_B reg hh Z w q hpc top p pk hp (fun _ _ => 0)
    (Readable.const 0) (fun _ _ => rfl) (fun x s _ _ _ => jb_nonnegative Z w q x s) b C
  simp only [PartnerAmount,mul_zero,D.mean_const] at bound
  unfold bSide Totals.takeB
  linarith only [bound,hβ]

end Reservations.Selection.System.Transfer
