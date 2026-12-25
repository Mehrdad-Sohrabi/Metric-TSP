import Reservations.DonorAdvanceSkyChoice
import Reservations.DonorAdvanceSource

/-! # §13. One primary record for both flows

The layout at a doubled high or unpaired doubled low row now
determines both its ordinary-incidence menu and the count used by
the primary and isolated estimates.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge UpperPanel
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k l i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

include reg hh
theorem tally (rest : D.ChildRestriction) (hq : Z k = .single q) (g : Sky.Good q) (fit : Sky.Fits P t) :
    HighTally Z q (Sky.cap t) ∧ Isolated.paid Z q (Sky.cap t) := by
  have lt := panel_below P reg hh g.1
  cases t with
  | none =>
    change D.Fresh (adjoin (D.mark q.i) P.rows) at fit
    refine ⟨⟨?_,by decide,by decide,⟨by simp [Sky.cap],fun _ _ => ⟨P,.inl fit⟩,
      by simp [Sky.cap]⟩,by simp [ShortRecord,Sky.cap]⟩,?_⟩
    · norm_num [Sky.cap]
      exact census_free P lt reg hh rest hq fit
    intro hp _ _ _
    norm_num [Sky.cap]
    exact Isolated.promoted_free P lt reg hh rest hq hp fit
  | some u =>
    have own : u = .fu → ∃ y, D.mark y = row q := by
      rintro rfl
      exact (g.2.2 P fit).elim
    change D.mark q.i = UpperPanel.value P u at fit
    refine ⟨⟨census_known P lt reg hh rest hq u fit own,?_,?_,
      form_record P hh rest u fit own,fun sh h => ⟨P,short_four P reg hh sh fit h⟩⟩,
      fun hp _ _ yes => Isolated.promoted_known P lt reg hh rest hq hp yes u fit⟩
    all_goals cases u <;> decide

theorem pick (rest : D.ChildRestriction) (h : active Z k) (hq : Z k = .single q) :
    Pick Z q (Sky.cap (entry h).t) ∧ Isolated.paid Z q (Sky.cap (entry h).t) := by
  obtain ⟨v,hv,g,P,t,f⟩ := entry h
  obtain rfl := Profile.single.inj (hq.symm.trans hv)
  obtain ⟨a,b⟩ := tally reg hh rest hq g f
  have eq : D.height (D.mark q.k) = D.ht q.i := g.1
  exact ⟨⟨a.count,fun _ _ => a,fun _ lt => (lt.ne eq.symm).elim,
    fun r => (r.elim (fun no => no g.2.1) (fun h => h.2.ne eq.symm)).elim⟩,b⟩

theorem selection (rest : D.ChildRestriction) (Z : D.Family) :
    ∃ raw : J → ℕ, PrimaryRecords Z raw ∧
      (∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j)) ∧
      (∀ j (q : D.SinglePair j), Z j = .single q → Isolated.paid Z q (raw j)) ∧
      Adaptive.Model.matched Z raw ∧ matched Z raw := by
  obtain ⟨base,_,sel,paid,matched⟩ := Adaptive.Model.selection reg hh rest Z
  let raw (k : J) := if h : active Z k then Sky.cap (entry h).t else base k
  have ch (k : J) (q : D.SinglePair k) (hq : Z k = .single q) :
      Pick Z q (raw k) ∧ Isolated.paid Z q (raw k) := by
    unfold raw
    split
    next h => exact pick reg hh rest h hq
    exact ⟨sel k q hq,paid k q hq⟩
  have ma : Adaptive.Model.matched Z raw := by
    intro k h
    let T := Adaptive.Model.entry h
    unfold raw
    rw [dite_eq_right (below T.hp T.good.1)]
    exact matched k h
  refine ⟨raw,primary_records reg hh raw ?_ ?_ ?_ ?_,
    fun j q hz => (ch j q hz).1,fun j q hz => (ch j q hz).2,ma,fun _ h => dite_eq_left h⟩
  · exact fun j q h _ _ => (ch j q h).1.count
  · exact fun j q h _ tw e _ => ((ch j q h).1.high tw e).exceptional
  · exact fun j q h _ tw e _ _ => ((ch j q h).1.high tw e).short
  exact fun j q h _ tw lt no _ => ((ch j q h).1.low tw lt no).special

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Higher.selection
