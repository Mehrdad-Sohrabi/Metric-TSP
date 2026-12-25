import Reservations.PaperTwinMean

/-!
# A lower triple with an already fixed witness sign

When the residual has two representations and w is above its top,
there is a triple with w and two lower witnesses subject to consistent
zero tests. If both natural triples are obstructed, use the partner
of w and the two lower witnesses instead. One remaining fair sign
then yields the extra 1/32 on the B panel.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (q : D.SinglePair j) (p : D.SinglePair q.k)

structure UsableTriple where
  k : J
  t : J
  v : Bool
  d : Bool
  e : Bool
  ne : k ≠ t
  lo : D.ht k < D.ht p.i
  lt : D.ht t < D.ht p.i
  eq : D.mark q.i = D.value p.i v + (D.value k d + D.value t e)
  off : outside_two (row q) (D.mark k) (D.mark t)
  off' : outside_two (row q + D.mark p.i) (D.mark k) (D.mark t)

theorem late_triple (hh : D.Distinct) (pk : p.k = q.i)
    (P : ResidualPair D (row q)) (lt : D.ht P.k < D.ht p.i) :
    Nonempty (UsableTriple q p) := by

  have nw : row q ≠ D.mark p.i := by
    intro eq
    have h := partner_sum q pk
    rw [eq,D.mark_partner] at h
    exact hh.sep _ _ _ h
  have z : row q + D.mark p.i ≠ 0 :=
    fun h => nw (add_right_cancel (h.trans (double_zero _).symm))
  by_cases bad : row q + D.mark p.i + D.mark P.k = 0
  · have h : row q + D.mark p.i = D.mark P.k :=
      add_right_cancel (bad.trans (double_zero _).symm)
    have e : D.mark q.i = D.value p.i (!p.b) + (D.value P.t P.e + D.value P.z P.f) := by
      rw [partner_sum q pk,←P.owner,←h,←D.mark_partner,add_add_add_comm,double_zero,add_zero]
    refine ⟨⟨P.t,P.z,!p.b,P.e,P.f,P.distinct hh,P.tk.trans lt,P.zk.trans lt,e,?_,?_⟩⟩
    · have non (u : A) (hu : D.Below (D.ht P.k) u) : row q + u ≠ 0 := by
        intro eq
        have he : row q = u := add_right_cancel (eq.trans (double_zero _).symm)
        have nz := (congrArg (D.test (D.ht P.k)) he).trans (hu _ le_rfl)
        exact one_ne_zero (P.top.2.symm.trans nz)
      have t : D.Below (D.ht P.k) (D.mark P.t) := fun n hn => D.mark_lower _ n (P.tk.le.trans hn)
      have u : D.Below (D.ht P.k) (D.mark P.z) := fun n hn => D.mark_lower _ n (P.zk.le.trans hn)
      exact ⟨row_nz q hh,non _ t,non _ u,by rw [add_assoc];exact non _ (D.below_add t u)⟩
    rw [h]
    have ne₁ : D.mark P.k + D.mark P.t ≠ 0 :=
      fun e => D.ht_ne P.tk (hh.inj (add_right_cancel (e.trans (double_zero _).symm)))
    have ne₂ : D.mark P.k + D.mark P.z ≠ 0 :=
      fun e => D.ht_ne P.zk (hh.inj (add_right_cancel (e.trans (double_zero _).symm)))
    exact ⟨hh.nz _,ne₁,ne₂,by
      rw [add_assoc]
      exact fun e => P.independent hh (add_right_cancel (e.trans (double_zero _).symm))⟩
  rcases P.four_neq hh z bad with a | a
  · exact ⟨⟨P.k,P.t,p.b,P.d,P.e,D.ht_ne P.tk,lt,P.tk.trans lt,
      (partner_sum q pk).trans (congrArg (D.value p.i p.b + ·) P.left),off_self P.tk P.left,a⟩⟩
  exact ⟨⟨P.k,P.z,p.b,!P.d,P.f,D.ht_ne P.zk,lt,P.zk.trans lt,
    (partner_sum q pk).trans (congrArg (D.value p.i p.b + ·) P.right),off_self P.zk P.right,a⟩⟩

namespace UsableTriple
variable {q p} (U : UsableTriple q p)

def orient (s : J → Bool) :=
  Even (pop (decide ((!p.b) = U.v)) + pop (decide (s U.k = U.d)) + pop (decide (s U.t = U.e)))

def weight (x : Mask A) (s : J → Bool) :=
  ind (x (D.mark U.k) = 0 ∧ x (D.mark U.t) = 0) * ind (U.orient s)

theorem fair (s : J → Bool) :
    ind (U.orient s) + ind (U.orient (flip U.t s)) = 1 := by
  have opp : pop (decide (s U.t = U.e)) + pop (decide ((!s U.t) = U.e)) = 1 := by
    cases he : U.e <;> cases hs : s U.t <;> simp [pop]
  simp only [orient,Nat.even_iff,flip,U.ne,↓reduceIte]
  unfold ind
  split_ifs <;> norm_num
  all_goals omega

theorem readable (pk : p.k = q.i) : D.Readable (D.ht q.i) U.weight := by
  have pi := p.earlier
  rw [pk] at pi
  have a := (readable_mark (D:=D) U.k).mono (U.lo.trans pi).le
  have b := (readable_mark (D:=D) U.t).mono (U.lt.trans pi).le
  have c := Readable.coin (D:=D) (U.lo.trans pi)
  have d := Readable.coin (D:=D) (U.lt.trans pi)
  exact (a.comp₂ b Prod.mk).comp₂ (c.comp₂ d Prod.mk)
    (fun u v => ind (u.1=0 ∧ u.2=0) *
      ind (Even (pop (decide ((!p.b) = U.v)) +
        pop (decide (v.1 = U.d)) + pop (decide (v.2 = U.e)))))

theorem blind (x : Mask A) (s : J → Bool) : U.weight x (flip p.i s) = U.weight x s := by
  simp only [weight,orient,flip,(D.ht_ne U.lo).symm,(D.ht_ne U.lt).symm,↓reduceIte]

variable [Fintype J]
theorem amount (reg : D.Regular) (hh : D.Distinct)
    (ta : D.Top (D.ht p.i) (D.mark q.i)) (lo : D.Below (D.ht p.i) (row q)) :
    1/64 ≤ PartnerAmount q p false U.weight := by
  let f (x : Mask A) := (1 - miss (row q) x) * (miss (D.mark p.i) x *
    ind (x (D.mark U.k) = 0 ∧ x (D.mark U.t) = 0))
  have low (i : J) (lt : D.ht i ≤ D.ht p.i) : D.Earlier (D.ht p.i) (miss (D.mark i)) :=
    D.earlier_miss (fun n hn => D.mark_lower i n (lt.trans hn))
  have early : D.Earlier (D.ht p.i) f := by
    intro l hl x
    have e (i : J) (lt : D.ht i < D.ht p.i) :
        miss (D.mark i) (x + D.test l) = miss (D.mark i) x := low i lt.le l hl x
    unfold f
    rw [ind_and,ind_and]
    simp only [D.earlier_miss lo l hl x,low _ le_rfl l hl x]
    simp only [miss] at e
    rw [e _ U.lo,e _ U.lt]
  have lower : 1/16 ≤ D.E 0 f := mixed_triple_lower reg hh
    (fun n hn => lo n ((D.bound p.i).le.trans hn)) (D.mark_below _) (D.mark_below _) U.off U.off'
  have eq (x : Mask A) (s : J → Bool) :
      (1 - miss (row q) x) * (miss (D.mark q.i) x * (miss (D.mark p.i) x * U.weight x s)) =
      miss (D.mark q.i) x * f x * ind (U.orient s) := by
    unfold f weight
    ring
  simp only [PartnerAmount,Bool.false_eq_true,↓reduceIte]
  rw [funext fun x => funext (eq x),D.mean_half U.t _ U.orient U.fair,D.fair_draw ta (D.bound p.i) early]
  linarith only [lower]

theorem pays (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (no : ¬ D.Represented (D.mark q.i)) : OffersPartner w q p false U.weight := by
  intro x s a wm n
  have he : ((Profile.single q).item x s).key = 33 := a
  have h0 : number (Z q.i).code = 0 := no_code no
  change U.weight x s ≤ panelExcess (Profile.single q) 33 _ _ x s
  unfold weight
  rw [ind_mul_ind]
  by_cases hit : (x (D.mark U.k) = 0 ∧ x (D.mark U.t) = 0) ∧ U.orient s
  · rw [ind_oneP hit]
    obtain ⟨l,v,d⟩ := symbol_three.mp ((key33_iff q x s).mp he).1
    have tr : D.TripleEvent x s q.i :=
      ⟨l,p.i,U.k,U.t,U.v,U.d,U.e,D.ht_ne U.lo,D.ht_ne U.lt,U.ne,U.eq,
        wm,hit.1.1,hit.1.2,by rw [bool_neP n];exact hit.2⟩
    obtain ⟨bad,hp⟩ := code_zero_empty h0
    have src := src_ge_fee_zero reg hh Z w hw q.b false (q.earlier.trans q.below)
      h0 l (by simp [v]) d
    have lower := w.zeroBudget q.i bad hp q.b false
    have upper : (1/2:ℝ) ≤ D.stageMean q.i q.b false false (fun _ _ => 1) := by
      rw [stage_one reg hh (Z q.i) q.b false];norm_num
    have fee := (D.extend_bounds (fun x s => (w.zeroRange q.i x s).2) lower upper x s).1
    have pay := (ht q.i x s h0 tr).symm.le.trans (fee.trans src)
    unfold panelExcess Profile.event
    rw [ind_oneP he,one_mul]
    exact le_min le_rfl (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 pay)
  rw [ind_zeroP hit]
  exact jb_nonnegative Z w q _ _

end UsableTriple

variable [Fintype J]
theorem late_plain_B (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (ta : D.Top (D.ht p.i) (D.mark q.i)) (no : ¬D.Represented (D.mark q.i))
    (P : ResidualPair D (row q)) (lt : D.ht P.k < D.ht p.i)
    (hβ : (w.numbers j).β ≤ 40) (b C : Bool) : bSide w q b C := by
  obtain ⟨U⟩ := late_triple q p hh pk P lt
  have e := partner_base_B reg hh Z w q hpc top p pk hp U.weight
    (U.readable pk) U.blind (U.pays reg hh Z w hw ht no) b C
  have h := U.amount reg hh ta (below_of_top_lt P.top lt)
  unfold bSide Totals.takeB
  linarith only [e,h,hβ]

end Reservations.Selection.System.Transfer
