import Reservations.DonorAdvanceSplit

/-! # §13. Complete pairs and unaffected incidences for the common layout assignment -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

theorem ticket_zero (h : hasEntry Z j) (k : J) :
    ticket D (HighRebate.omitted Z) j k = 0 := by
  have off (x : Mask A) (s : J → Bool) : ¬HighRebate.omitted Z j k x s := by
    intro z
    obtain ⟨p,hp,yes⟩ := HighRebate.eligible z
    exact absent hp (fun g => yes.2.1 g.2.1) h
  simp [ticket,ticks,ind,off,D.mean_const]

theorem ticket_le (Z : D.Family) (raw : J → ℕ) (j k : J) :
    ticket D (HighRebate.omitted Z) j k ≤ cost Z raw j k := by
  by_cases h : hasEntry Z j
  · rw [ticket_zero h]
    exact nonnegative h
  rw [cost,dite_eq_right h]
  exact (ordinary_ticket ..).trans (MatePay.more ..)

theorem price_le (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (cost Z raw) j k ≤ adjusted Z (ticket D (HighRebate.omitted Z)) j k :=
  sub_le_sub_left (add_le_add (ticket_le ..) (ticket_le ..)) _

include reg hh
theorem inactive (h : ¬hasEntry Z j) : ¬active Z j := by
  rintro ⟨⟨p,hp,g,_⟩⟩
  exact h (present reg hh hp g)

theorem carry (h : ¬hasEntry Z j) (v : ¬hasEntry Z k)
    (z : Due Z (MatePay.cost Z raw) (Adaptive.select Z M) j k i b) :
    Due Z (cost Z raw) (select Z M) j k i b := by
  simpa only [Due,adjusted,cost,quote,select,Adaptive.select,dite_eq_right h,
    dite_eq_right v,dite_eq_right (inactive reg hh h),dite_eq_right (inactive reg hh v)] using z

theorem cover (a : Adj Z j k) :
    adjusted Z (cost Z raw) j k ≤ adjusted Z (ticket D (omitAt Z)) j k := by
  have step {j k} (h : Adj Z j k) : ticket D (omitAt Z) j k ≤ cost Z raw j k := by
    by_cases z : hasEntry Z j
    · rw [boost_zero reg hh h (entry z).hp (entry z).good]
      exact nonnegative z
    rw [cost,dite_eq_right z]
    apply le_trans _ (MatePay.more ..)
    rw [pay,dite_eq_right (inactive reg hh z)]
    apply le_trans _ (le_max_left ..)
    apply le_trans _ (le_max_left ..)
    exact (le_add_of_nonneg_right (bonus_nn Z raw j k)).trans
      (le_add_of_nonneg_right (RSingle.taken_nn ..))
  exact sub_le_sub_left (add_le_add (step a) (step a.symm)) _

theorem pair (w : SheetsRich Z raw M) (v : LocalMenus Z (count Z raw) (select Z M))
    (a : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (t : q.i = i) (pick : Pick Z p (raw j)) :
    Due Z (cost Z raw) (select Z M) j k i b ∧ Due Z (cost Z raw) (select Z M) k j i b := by
  have E := edge reg hh a p q e
  by_cases h : hasEntry Z j
  · obtain ⟨B,l,good,fit,m,_⟩ := present_data (M:=M) hp h
    obtain ⟨u,y⟩ := complete reg hh good fit v a e hp hq rq t m
    exact ⟨(cover reg hh a).trans ((adjusted_upper hh a e _).trans u),
      (cover reg hh a.symm).trans ((adjusted_upper hh a.symm E.flip.slot _).trans y)⟩
  have d := absent hq (fun g => g.2.2 ⟨_,_,E.flip.lower hh t⟩)
  have z := regular_pair reg hh w a e hp hq rp rq t pick
  have hi := inactive reg hh h
  have di := inactive reg hh d
  exact ⟨carry reg hh h d ((MatePay.compare ..).trans (Adaptive.carry hi di z.1)),
    carry reg hh d h ((MatePay.compare ..).trans (Adaptive.carry di hi z.2))⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.pair
