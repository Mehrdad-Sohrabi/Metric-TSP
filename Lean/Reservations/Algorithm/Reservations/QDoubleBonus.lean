import Reservations.QDoubleBook
/-! # §13. The double-row surplus has only one eligible recipient -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def Receives (Z : D.Family) (j k : J) : Prop :=
  ∃ p : D.SinglePair j, Z j = .single p ∧ Boost p ∧
    ∃ i b, row p = D.mark i ∧ singletonRow D j k = D.value i b

def bonus (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  if Receives Z j k then surplus Z (Isolated.revise Z (booked Z raw)) j else 0

def credits (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  ticket D (omitAt Z) j k + bonus Z raw j k

theorem bonus_nn (Z : D.Family) (raw : J → ℕ) (j k : J) : 0 ≤ bonus Z raw j k := by
  unfold bonus
  split
  · exact surplus_nn _ _ _
  exact le_rfl

theorem after_bonus (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (credits Z raw) j k ≤ adjusted Z (ticket D (omitAt Z)) j k - bonus Z raw j k := by
  unfold adjusted credits
  linarith only [bonus_nn Z raw k j]

theorem credit_le (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (credits Z raw) j k ≤ adjusted Z (ticket D (omitAt Z)) j k :=
  (after_bonus Z raw j k).trans (sub_le_self _ (bonus_nn ..))

include reg hh
theorem boost_zero (a : Adj Z j k) (hp : Z j = .single p) (t : Boost p) :
    ticket D (omitAt Z) j k = 0 := by
  have off (x : Mask A) (s : J → Bool) : ¬omitAt Z j k x s := by
    rintro (((u|u)|u)|u)
    · exact t.1.asymm (EmptyRow.receiving reg hh a p
        (u.resolve_left (EmptyRow.ineligible hp t.2.1.repr))).2.2
    · exact EmptyRow.not_active hp (fun h => t.1.asymm h.1) u
    · exact t.1.asymm (Switched.facts hp u).2.1
    exact t.2.2 (debit_info a hp u).1.2
  simp [ticket,ticks,ind,off,D.mean_const]

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg
theorem sole_recipient (a : Adj Z j k) (c : Adj Z j l) (ne : k ≠ l)
    (h : Receives Z j k) (g : Receives Z j l) : False := by
  obtain ⟨p,hp,t,i,b,r,e⟩ := h
  obtain ⟨q,hq,_,u,d,s,v⟩ := g
  obtain rfl := Profile.single.inj (hp.symm.trans hq)
  obtain rfl := hh.inj (r.symm.trans s)
  have opp : d = !b := bool_neP (fun z => nonsingleton hh ne (by rw [e,v,z]))
  have pair : row p = singletonRow D j k + singletonRow D j l := by
    rw [e,v,opp,D.partner,r]
  exact no_multiple reg hh a c pair hg (.inl t.2.1)

theorem credit_splits (pre : PrimaryRecords Z raw) :
    Splits Z (Isolated.revise Z (booked Z raw)) (credits Z raw) := by
  have base := (PartnerCharge.accounts reg hh pre).splits
  have same {j k} {p : D.SinglePair j} (hp : Z j = .single p) (no : ¬Boost p) :
      ¬Receives Z j k := by
    rintro ⟨q,hq,t,_⟩
    obtain rfl := Profile.single.inj (hp.symm.trans hq)
    exact no t
  constructor
  · intro j k a
    exact add_nonneg (base.nn a) (bonus_nn ..)
  · intro j k a
    obtain ⟨p,hp⟩ := a.is_single
    by_cases t : Boost p
    · rw [credits,boost_zero reg hh a hp t,zero_add,bonus]
      split
      · exact le_rfl
      exact surplus_nn ..
    rw [credits,bonus,ite_eq_right (same hp t),add_zero]
    have h := base.one a
    simpa only [surplus,local_single _ p hp,unchanged hp t] using h
  · intro j k l a c ne
    obtain ⟨p,hp⟩ := a.is_single
    by_cases t : Boost p
    · simp only [credits,boost_zero reg hh a hp t,boost_zero reg hh c hp t,zero_add,bonus]
      split_ifs with r s
      · exact (sole_recipient reg hh hg a c ne r s).elim
      · exact le_of_eq (add_zero _)
      · exact le_of_eq (zero_add _)
      simpa using surplus_nn Z (Isolated.revise Z (booked Z raw)) j
    simp only [credits,bonus,ite_eq_right (same hp t),add_zero]
    have h := base.two a c ne
    simpa only [surplus,local_single _ p hp,unchanged hp t] using h

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.credit_splits
