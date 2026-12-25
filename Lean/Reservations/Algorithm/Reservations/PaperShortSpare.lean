import Reservations.PaperShortRecord

/-!
# The extra triple in the 1612 record

When J=0 and U=1 the full regime does not apply. The relation
D₀=U+H+K leaves one active lower witness. Choose the corresponding
triple, with the sign of w already fixed negative. Flipping the
common upper sign exchanges its success and failure.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}

theorem even_when_match {a b c d e f : Bool} (h : a ≠ d) (m : (b = e ↔ c = f)) :
    Even (pop (decide (a=d)) + pop (decide (b=e)) + pop (decide (c=f))) := by
  by_cases v : b=e
  · simp [pop,h,v,m.mp v]
  simp [pop,h,v,mt m.mpr v]

namespace ResidualPair
variable (P : ResidualPair D (row q))

def success (x : Mask A) (s : J → Bool) : Prop :=
  if x (D.mark P.t) = 0 then s P.k = P.d ↔ s P.t = P.e
  else s P.k = !P.d ↔ s P.z = P.f

def spare (x : Mask A) (s : J → Bool) := ind (P.opposite x ∧ P.success x s)

theorem spare_disjoint (lt : D.ht p.i < D.ht P.k) (x : Mask A) (s : J → Bool)
    (h : (P.firstShort lt).cover x) : P.spare x s = 0 := by
  exact ind_zeroP fun t => zero_ne_one (h.2.symm.trans t.1.2)

theorem spare_blind (lt : D.ht p.i < D.ht P.k) (nt : p.i ≠ P.t) (nz : p.i ≠ P.z)
    (x : Mask A) (s : J → Bool) : P.spare x (flip p.i s) = P.spare x s := by
  simp only [spare,success,flip,D.ht_ne lt,nt.symm,nz.symm,↓reduceIte]

theorem spare_fair (x : Mask A) (s : J → Bool) :
    P.spare x s + P.spare x (flip P.k s) = ind (P.opposite x) := by
  have odd (a b : Bool) (f : Prop) : ind (a=b ↔ f) + ind ((!a)=b ↔ f) = 1 := by
    cases a <;> cases b <;> by_cases g : f <;> simp [ind,g]
  simp only [spare,success,flip,(D.ht_ne P.tk).symm,(D.ht_ne P.zk).symm,↓reduceIte,
    ind_and,← mul_add]
  split <;> rw [odd,mul_one]

theorem spare_read (top : D.Top (D.ht q.i) (D.mark q.k)) :
    D.Readable (D.ht q.i) P.spare := by
  have k := D.lower_top P.top (D.translate _ top q.b)
  have a := (readable_mark (D:=D) P.k).mono k.le
  have v := (readable_value (D:=D) P.k P.d).mono k
  have test : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => P.opposite x) :=
    a.comp₂ v (fun u y => u=0 ∧ y=1)
  have h := (readable_mark (D:=D) P.t).mono (P.tk.trans k).le
  have c := Readable.coin (D:=D) k
  have t := Readable.coin (D:=D) (P.tk.trans k)
  have z := Readable.coin (D:=D) (P.zk.trans k)
  have sg : D.Readable (D.ht q.i) P.success :=
    (h.comp₂ c Prod.mk).comp₂ (t.comp₂ z Prod.mk)
      (fun u v => if u.1=0 then u.2=P.d ↔ v.1=P.e else u.2=(!P.d) ↔ v.2=P.f)
  exact test.comp₂ sg (fun a b => ind (a ∧ b))

theorem spare_hit (hh : D.Distinct) (pk : p.k = q.i) (rel : D.mark q.i = P.form .UHK)
    (x : Mask A) (s : J → Bool) (a : x (D.mark q.i) = 0)
    (m : x (D.mark p.i) = 0) (n : s p.i ≠ p.b) (hit : P.opposite x ∧ P.success x s) :
    D.TripleEvent x s q.i := by
  obtain ⟨lt,nt,nz⟩ := P.record_geometry hh pk rel
  obtain ⟨⟨high,one⟩,hs⟩ := hit
  unfold success at hs
  by_cases l : x (D.mark P.t) = 0
  · rw [ite_eq_left l] at hs
    exact ⟨a,p.i,P.k,P.t,p.b,P.d,P.e,(D.ht_ne lt).symm,nt,D.ht_ne P.tk,
      (partner_sum q pk).trans (congrArg (D.value p.i p.b + ·) P.left),
      m,high,l,even_when_match n hs⟩
  have z := (P.exactly_one rel x a one).resolve_left l
  rw [ite_eq_right l] at hs
  exact ⟨a,p.i,P.k,P.z,p.b,!P.d,P.f,(D.ht_ne lt).symm,nz,D.ht_ne P.zk,
    (partner_sum q pk).trans (congrArg (D.value p.i p.b + ·) P.right),
    m,high,z,even_when_match n hs⟩

variable [Fintype J]
theorem spare_offer (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (pk : p.k = q.i) (no : ¬D.Represented (D.mark q.i)) (rel : D.mark q.i = P.form .UHK)
    (isC : Bool) : OffersPartner w q p isC P.spare := by
  intro x s e m n
  let k : ℕ := if isC then 55 else 33
  have a : ((Profile.single q).item x s).key = k := e
  have on : x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
    cases isC
    · obtain ⟨lo,_,neg⟩ := symbol_three.mp ((key33_iff q x s).mp e).1
      exact ⟨lo,neg⟩
    obtain ⟨lo,_,neg⟩ := symbol_five.mp ((key55_iff q x s).mp e).1
    exact ⟨lo,neg⟩
  change P.spare x s ≤ panelExcess (Profile.single q) k _ _ x s
  by_cases hit : P.opposite x ∧ P.success x s
  · have tr := P.spare_hit hh pk rel x s on.1 m n hit
    have h0 : number (Z q.i).code = 0 := no_code no
    obtain ⟨bad,hp⟩ := code_zero_empty h0
    let v := decide (x (D.value q.i q.b) = 0)
    have src := src_ge_fee_zero reg hh Z w hw q.b v (q.earlier.trans q.below)
      h0 on.1 rfl on.2
    have lower := w.zeroBudget q.i bad hp q.b v
    have upper : (1/2:ℝ) ≤ D.stageMean q.i q.b v false (fun _ _ => 1) := by
      rw [stage_one reg hh (Z q.i) q.b v];norm_num
    have fee := (D.extend_bounds (fun x s => (w.zeroRange q.i x s).2) lower upper x s).1
    have pay := (ht q.i x s h0 tr).symm.le.trans (fee.trans src)
    unfold panelExcess Profile.event
    rw [ind_oneP a,one_mul]
    exact (ind_le_one _).trans (le_min le_rfl (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 pay))
  exact (ind_zeroP hit).le.trans (mul_nonneg (ind_nonneg _) (le_min zero_le_one
    (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1)))

end ResidualPair
end Reservations.Selection.System.Transfer
