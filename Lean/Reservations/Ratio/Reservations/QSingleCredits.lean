import Reservations.QSingleBook
/-! # §13. Combine ordinary triple payments, complete pairs and double-row rebates -/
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

namespace RSingle
def paid (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  credits Z raw j k + ticket D (taken Z) j k

theorem taken_nn (Z : D.Family) (j k : J) : 0 ≤ ticket D (taken Z) j k := by
  unfold ticket ticks
  apply mul_nonneg (by norm_num)
  rw [←D.mean_const 0]
  exact D.mean_mono fun _ _ => ind_nonneg _

theorem after_paid (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (paid Z raw) j k ≤ adjusted Z (credits Z raw) j k := by
  unfold adjusted paid
  exact sub_le_sub_left (add_le_add (le_add_of_nonneg_right (taken_nn ..))
    (le_add_of_nonneg_right (taken_nn ..))) _

include reg hh
theorem clear (a : Adj Z j k) (hp : Z j = .single p) (t : Eligible p) :
    credits Z raw j k = 0 := by
  have off (x : Mask A) (s : J → Bool) : ¬omitAt Z j k x s := by
    rintro (((u|u)|u)|u)
    · exact t.level.not_gt (EmptyRow.receiving reg hh a p
        (u.resolve_left (EmptyRow.ineligible hp t.1))).2.2
    · exact EmptyRow.not_active hp (fun h => t.level.not_gt h.1) u
    · exact t.level.not_gt (Switched.facts hp u).2.1
    exact t.2.2.1 (debit_info a hp u).1.2
  have no : ¬Receives Z j k := by
    rintro ⟨q,hq,g,_⟩
    obtain rfl := Profile.single.inj (hp.symm.trans hq)
    exact t.2.1 g.2.1
  simp [credits,ticket,ticks,ind,off,D.mean_const,bonus,no]

theorem payments [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw) :
    Splits Z (Isolated.revise Z (raised Z raw)) (paid Z raw) := by
  have base := credit_splits reg hh hg pre
  constructor
  · intro j k a
    exact add_nonneg (base.nn a) (taken_nn ..)
  · intro j k a
    obtain ⟨p,hp⟩ := a.is_single
    by_cases t : Eligible p
    · rw [paid,clear reg hh a hp t,zero_add]
      exact one reg hh a
    rw [paid,none hp t,add_zero]
    have h := base.one a
    simpa only [surplus,local_single _ p hp,off hp t] using h
  · intro j k l a c ne
    obtain ⟨p,hp⟩ := a.is_single
    by_cases t : Eligible p
    · simp only [paid,clear reg hh a hp t,clear reg hh c hp t,zero_add]
      exact two reg hh a c ne
    simp only [paid,none hp t,add_zero]
    have h := base.two a c ne
    simpa only [surplus,local_single _ p hp,off hp t] using h

theorem actual_cost (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b) :
    adjusted Z (paid Z raw) j k ≤ ticks D (remainder Z (taken Z) j k i b) := by
  apply le_trans _ (adjusted_upper hh h e _)
  have nn (a b : J) : 0 ≤ credits Z raw a b := by
    apply add_nonneg _ (bonus_nn ..)
    unfold ticket ticks
    apply mul_nonneg (by norm_num)
    rw [←D.mean_const 0]
    exact D.mean_mono fun _ _ => ind_nonneg _
  unfold adjusted paid
  exact sub_le_sub_left (add_le_add (le_add_of_nonneg_left (nn ..)) (le_add_of_nonneg_left (nn ..))) _

end RSingle
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.payments
