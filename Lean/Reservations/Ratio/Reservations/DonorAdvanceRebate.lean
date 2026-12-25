import Reservations.DonorAdvanceTriple

/-! # §13. Reuse the primary allowance at a high owner

A live cut to a represented, unprotected lower owner forces that owner
to be locked. Its unique representation then has an inactive lower mark.
This excludes the ordinary triple rebate on the same draw. Two separate
cut rebates would give a forbidden pair of incidences in the graphic system.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

namespace HighRebate
open RSingle

def cut (Z : D.Family) : Omitted J A := fun j k x s =>
  ∃ p : D.SinglePair j, Z j = .single p ∧ Eligible p ∧ preliminary Z p x s ∧
    ∃ i b, live Z j k i b x s ∧ row p = D.mark i ∧ locked Z i x

def omitted (Z : D.Family) : Omitted J A := fun j k x s =>
  triple Z j k x s ∨ cut Z j k x s

def cost (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  max (Turning.total Z raw j k) (ticket D (omitted Z) j k)

theorem old (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (cost Z raw) j k ≤ adjusted Z (Turning.total Z raw) j k :=
  sub_le_sub_left (add_le_add (le_max_left ..) (le_max_left ..)) _

theorem new (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (cost Z raw) j k ≤ adjusted Z (ticket D (omitted Z)) j k :=
  sub_le_sub_left (add_le_add (le_max_right ..) (le_max_right ..)) _

theorem eligible (z : omitted Z j k x s) : ∃ p : D.SinglePair j, Z j = .single p ∧ Eligible p := by
  rcases z with ⟨p,_,_,_,hp,_,yes,_⟩|⟨p,hp,yes,_⟩ <;> exact ⟨p,hp,yes⟩

def budget (Z : D.Family) (j : J) : SharedBits.Event J A :=
  match Z j with
  | .single p => if Eligible p then RSingle.invoice Z p else primary Z j
  | _ => primary Z j

def tally (Z : D.Family) (raw : J → ℕ) (j : J) :=
  match Z j with
  | .single p => if Eligible p then ⌈RSingle.bill Z p⌉₊ else raw j
  | _ => raw j

include reg hh
theorem cut_of_live (a : Adj Z j k) (hp : Z j = .single p) (hi : high p)
    (rep : D.Represented (row p)) (own : row p = D.mark i)
    (hit : live Z j k i b x s) (pre : preliminary Z p x s)
    (pos : D.PositiveC x s p.k (!p.c)) (unseen : ¬(Z i).protectedAt x s) :
    cut Z j k x s := by
  have lt : level D i < level D j := by
    have u : Paths.Uses D p.k j p.c := ⟨_,_,p.earlier,p.pair.trans (add_comm _ _)⟩
    rw [u.lvl reg hh]
    apply D.lower_top (D.height_top reg (hh.nz i))
    rw [←own]
    exact rowLow p
  have noUp : ¬upfront Z i x s := by
    intro up
    obtain ⟨no,_⟩ := code_zero_empty (Z:=Z) up.1
    exact no (own ▸ rep)
  have lock : locked Z i x := by
    by_contra off
    have pair : D.PairEventAt x s j i p.k (!p.c) :=
      ⟨hit.2.1.1,hit.2.1.2.2.2.1,by rw [←own,slot_translated],pos⟩
    have charge : strict Z j x s :=
      ⟨i,p.k,!p.c,lt,pair,unseen,.inr ⟨noUp,fun r => off r.1⟩⟩
    exact hit.2.2.1 (.inr (.inr ⟨a.facts.1.1,fun z => hit.2.2.1 (.inl z),.inr charge⟩))
  have once : ¬ twice D (row p) := by
    rw [own]
    obtain ⟨w,_,_⟩ := lock
    rintro ⟨u,t⟩
    obtain ⟨m,c,lc,ec⟩ := t false
    obtain ⟨n,d,ld,ed⟩ := t true
    exact w.single ⟨u,m,n,false,c,d,lc,ld,ec,ed⟩
  exact ⟨p,hp,⟨rep,once,HigherOne.regular hi reg hh,.inr hi⟩,pre,i,b,hit,own,lock⟩

theorem exclusive (a : Adj Z j k) (t : triple Z j k x s) (v : cut Z j l x s) : False := by
  obtain ⟨p,q,u,d,hp,_,_,o,hit,tri,_⟩ := t
  obtain ⟨p',hp',_,_,i,_,_,own,w,_,off⟩ := v
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  have eq := own.symm.trans (edge reg hh a p q hit.2.1.2.2.1).left
  rcases lt_or_gt_of_ne (show D.ht u ≠ D.ht q.i from fun e => o.right (D.inj e.symm)) with h|h
  · rw [←(single_rep hh w h eq).2.2.1] at off
    exact off tri.2.2.1
  rw [←(single_rep hh w h (eq.trans (add_comm _ _))).2.2.1] at off
  exact off tri.2.1

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg
theorem separate (a : Adj Z j k) (c : Adj Z j l) (ne : k ≠ l)
    (u : omitted Z j k x s) (v : omitted Z j l x s) : False := by
  rcases u with u|u <;> rcases v with v|v
  · exact one_triple reg hh a c ne u v
  · exact exclusive reg hh a u v
  · exact exclusive reg hh c v u
  obtain ⟨p,hp,yes,_,i,b,m,r,_⟩ := u
  obtain ⟨q,hq,_,_,w,d,n,y,_⟩ := v
  obtain rfl := Profile.single.inj (hp.symm.trans hq)
  have eq := hh.inj (r.symm.trans y)
  subst w
  have e : singletonRow D j k = D.value i b := cancel_left m.2.1.2.2.1
  have g : singletonRow D j l = D.value i d := cancel_left n.2.1.2.2.1
  have opp : d = !b := bool_neP (fun z => nonsingleton hh ne (by rw [e,g,z]))
  have pair : row p = singletonRow D j k + singletonRow D j l := by rw [e,g,opp,D.partner,r]
  exact no_multiple reg hh a c pair hg (.inr (.inl ⟨yes.1,i,r.symm⟩))

def envelopes (reg : D.Regular) (hh : D.Distinct) (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw) : Envelopes Z (tally Z raw) (omitted Z) where
  cap := budget Z
  paid := by
    intro j k a
    obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    by_cases yes : Eligible p
    · rw [local_single _ p hp,firstCount,ite_eq_left yes.1]
      simp only [budget,tally,hp,ite_eq_left yes]
      exact Nat.le_ceil (RSingle.bill Z p)
    simpa only [budget,tally,hp,ite_eq_right yes,local_single _ p hp,primaryCount] using
      pre.primary_le reg hh p hp off
  contains := by
    intro j k a x s h
    obtain ⟨p,hp⟩ := a.is_single
    by_cases yes : Eligible p
    · simpa only [budget,hp,ite_eq_left yes] using RSingle.contains reg hh a hp yes h
    simpa only [budget,hp,ite_eq_right yes] using h
  restore := by
    intro j k a x s z
    obtain ⟨p,hp,yes⟩ := eligible z
    simp only [budget,hp,ite_eq_left yes]
    rcases z with z|⟨p',hp',_,h,i,b,ev,_⟩
    · exact triple_invoice reg hh a hp z
    obtain rfl := Profile.single.inj (hp.symm.trans hp')
    exact ⟨ev.2.1.1,.inl h,fun t => ev.2.2.1 (.inr (.inr ⟨a.facts.1.1,t⟩))⟩
  distinct := fun a c ne _ _ => separate reg hh hg a c ne

theorem splits (pre : PrimaryRecords Z raw) :
    Splits Z (Isolated.revise Z (raised Z raw)) (cost Z raw) := by
  have first := Turning.joint_splits reg hh hg pre
  have second := (envelopes reg hh hg pre).splits
  have same {j k} {p : D.SinglePair j} (a : Adj Z j k) (hp : Z j = .single p)
      (no : ¬Eligible p) : cost Z raw j k = Turning.total Z raw j k := by
    have off (x : Mask A) (s : J → Bool) : ¬omitted Z j k x s := by
      intro z
      obtain ⟨p',hp',yes⟩ := eligible z
      obtain rfl := Profile.single.inj (hp.symm.trans hp')
      exact no yes
    apply max_eq_left
    simpa [ticket,ticks,ind,off,D.mean_const] using first.nn a
  have use {j k} {p : D.SinglePair j} (a : Adj Z j k) (hp : Z j = .single p)
      (yes : Eligible p) : cost Z raw j k = ticket D (omitted Z) j k := by
    apply max_eq_right
    rw [Turning.original hp (fun h => yes.2.2.1 h.1.2),paid,RSingle.clear reg hh a hp yes,zero_add]
    exact ticks_mono fun _ _ z => .inl (extend z)
  constructor
  · intro j k a
    exact (first.nn a).trans (le_max_left ..)
  · intro j k a
    obtain ⟨p,hp⟩ := a.is_single
    by_cases yes : Eligible p
    · rw [use a hp yes]
      simpa only [surplus,local_single _ p hp,on hp yes,tally,hp,ite_eq_left yes] using second.one a
    rw [same a hp yes]
    exact first.one a
  · intro j k l a c ne
    obtain ⟨p,hp⟩ := a.is_single
    by_cases yes : Eligible p
    · rw [use a hp yes,use c hp yes]
      simpa only [surplus,local_single _ p hp,on hp yes,tally,hp,ite_eq_left yes] using second.two a c ne
    rw [same a hp yes,same c hp yes]
    exact first.two a c ne

end HighRebate
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate.splits
