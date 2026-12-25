import Reservations.PaperShortMask

/-!
# A represented lower donor in the short case

On the two full-regime mask tests, choose the upper sign of the lower
panel to match its lower witness. Freeze w at its negative sign if
that witness uses the same owner. The fresh sign still yields half
the available mask mass. The proof works for either single layout.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}

def MatchSign (p : D.SinglePair q.k) (h : D.SinglePair q.i)
    (x : Mask A) (s : J → Bool) :=
  s h.k = h.c ↔ x (D.mark h.i) ≠ 0 ∨ (if h.i = p.i then !p.b else s h.i) = h.b

namespace ShortPanel
variable (S : ShortPanel q p) (h : D.SinglePair q.i)

def selected (x : Mask A) (s : J → Bool) := ind (S.cover x) * ind (MatchSign p h x s)

theorem selected_blind (hk : h.k = S.k) (x : Mask A) (s : J → Bool) :
    S.selected h x (flip p.i s) = S.selected h x s := by
  by_cases a : h.i = p.i <;>
    simp only [selected,MatchSign,flip,hk,D.ht_ne S.wt,a,↓reduceIte]

theorem selected_flip (x : Mask A) (s : J → Bool) :
    S.selected h x s + S.selected h x (flip h.k s) = ind (S.cover x) := by
  have point (a b : Bool) (P : Prop) : ind (a=b ↔ P) + ind ((!a)=b ↔ P) = 1 := by
    cases a <;> cases b <;> by_cases e : P <;> simp [ind,e]
  unfold selected
  rw [←mul_add]
  simp only [MatchSign,flip,(D.ht_ne h.earlier).symm,↓reduceIte,point,mul_one]

theorem sign_pay (hk : h.k = S.k) (x : Mask A) (s : J → Bool)
    (st : D.symbol x s q.i q.b = 5) (n : s p.i ≠ p.b)
    (on : S.cover x) (a : MatchSign p h x s) :
    1 ≤ tableSource (Profile.single h).code ((Profile.single h).read x s) := by
  have key : x (D.mark h.k) = 0 := hk.symm ▸ on.1
  have v : x (D.value h.k h.c) = 0 := by rw [hk,active_bit _ S.d on.1,on.2]
  have e : (if h.i = p.i then !p.b else s h.i) = s h.i := by
    by_cases z : h.i = p.i
    · simp [z,bool_neP n]
    simp [z]
  unfold MatchSign at a
  rw [e] at a
  by_cases pos : s h.k = h.c
  · exact single_good_C h x s st key v pos (a.mp pos)
  have miss := mt a.mpr pos
  push Not at miss
  obtain ⟨m,b,_⟩ := symbol_five.mp st
  have u := (slot_pair h x m).trans v
  have l : D.symbol x s h.i h.b = 5 := symbol_five.mpr ⟨miss.1,u,miss.2⟩
  have k : D.symbol x s h.k h.c = 5 := symbol_five.mpr ⟨key,v,pos⟩
  simp only [Profile.read,singlePanel,m,l,k,(active_bit h.zero q.b m).trans b]
  exact source_C_full _ (single_layout h) _ (Or.inr (Or.inl rfl))

variable [Fintype J]

theorem selected_read (pk : p.k = q.i) : D.Readable (D.ht q.i) (S.selected h) := by
  have hi := h.earlier.trans h.below
  have a := Readable.coin (D:=D) h.below
  have b := (readable_mark (D:=D) h.i).mono hi.le
  have c := Readable.coin (D:=D) hi
  have sg : D.Readable (D.ht q.i) (MatchSign p h) :=
    a.comp₂ (b.comp₂ c Prod.mk) (fun k z =>
      k = h.c ↔ z.1 ≠ 0 ∨ (if h.i = p.i then !p.b else z.2) = h.b)
  exact (S.read pk).comp₂ sg (fun u v => u * ind v)

theorem selected_mean (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i) :
    1/64 ≤ PartnerAmount q p true (S.selected h) := by
  let W := fun x : Mask A => miss (row q) x * (miss (D.mark q.i) x * miss (D.mark p.i) x)
  let X : Draw J A := fun x s => W x * S.selected h x s
  have eq (x : Mask A) (s : J → Bool) :
      X x s + X x (flip h.k s) = W x * ind (S.cover x) := by
    unfold X
    rw [←mul_add,S.selected_flip]
  have hn := congrArg D.mean (funext fun x => funext (eq x))
  rw [D.mean_add,D.mean_flip] at hn
  have amount := S.amount_C reg hh pk
  unfold X W at hn
  simp only [PartnerAmount,↓reduceIte] at amount ⊢
  simp_rw [mul_assoc] at hn
  linarith only [hn,amount]

include S in
theorem marked_C (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (rep : D.Represented (D.mark q.i)) (hα : (w.numbers j).α ≤ 336)
    (b C : Bool) : cSide w q b C := by
  obtain ⟨v,hv,hk,_⟩ := selected_partner Z (S.lower_top pk) rep (S.lower_off hh pk)
  have lower : OffersPartner w q p true (S.selected v) := by
    intro x s e _ n
    have he : ((Profile.single q).item x s).key = 55 := e
    have pay := lower_source_point Z w q (.inl rfl) he
    rw [hv] at pay
    refine le_trans ?_ pay
    rw [selected,ind_mul_ind]
    by_cases hit : S.cover x ∧ MatchSign p v x s
    · rw [ind_oneP hit]
      exact S.sign_pay v hk x s ((key55_iff q x s).mp he).1 n hit.1 hit.2
    rw [ind_zeroP hit]
    exact (tableSource_range _ _).1
  have h := partner_base_C reg hh Z w q hpc top p pk hp _ (S.selected_read v pk)
    (S.selected_blind v hk) lower b C
  have y := S.selected_mean v reg hh pk
  unfold cSide Totals.takeC
  linarith only [h,y,hα]

end ShortPanel
end Reservations.Selection.System.Transfer
