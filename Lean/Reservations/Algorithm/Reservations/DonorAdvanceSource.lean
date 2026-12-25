import Reservations.DonorAdvanceChoice
import Reservations.IsoTodayPick

/-! # §13. Select one compatible primary record per owner -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel Isolated
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

include reg hh
theorem pick (h : hasEntry Z j) (hp : Z j = .single p) :
    Pick Z p (entry h).l.style.cap ∧ paid Z p (entry h).l.style.cap := by
  obtain ⟨p',hp',g,B,l,f⟩ := entry h
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  have t := tally reg hh hp g f
  have lo : D.ht p.i < D.height (D.mark p.k) := g.1
  exact ⟨⟨t.count,fun _ hi => (lo.ne' hi).elim,fun _ _ _ => t,
    fun u => (u.elim (fun n => n g.2.1) (fun z => g.2.2 z.1)).elim⟩,
    fun _ _ hi _ => (lo.ne' hi).elim⟩

theorem selection (rest : D.ChildRestriction) (Z : D.Family) :
    ∃ raw : J → ℕ, PrimaryRecords Z raw ∧
      (∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j)) ∧
      (∀ j (q : D.SinglePair j), Z j = .single q → paid Z q (raw j)) ∧
      matched Z raw := by
  have h (j : J) : ∃ n, (∀ q : D.SinglePair j, Z j = .single q → Pick Z q n ∧ paid Z q n) ∧
      ∀ g : hasEntry Z j, n = (entry g).l.style.cap := by
    by_cases g : hasEntry Z j
    · exact ⟨_,fun q hq => pick reg hh g hq,fun _ => rfl⟩
    by_cases ex : ∃ q, Z j = .single q
    · obtain ⟨q,hz⟩ := ex
      obtain ⟨n,p⟩ := select_paid reg hh rest q hz
      refine ⟨n,fun q' he => ?_,fun c => (g c).elim⟩
      obtain rfl := Profile.single.inj (hz.symm.trans he)
      exact p
    exact ⟨0,fun q hq => (ex ⟨q,hq⟩).elim,fun c => (g c).elim⟩
  choose raw sel mat using h
  refine ⟨raw,primary_records reg hh raw ?_ ?_ ?_ ?_,
    fun j q hz => (sel j q hz).1,fun j q hz => (sel j q hz).2,mat⟩
  · exact fun j q h _ _ => (sel j q h).1.count
  · exact fun j q h _ tw e _ => ((sel j q h).1.high tw e).exceptional
  · exact fun j q h _ tw e _ _ => ((sel j q h).1.high tw e).short
  exact fun j q h _ tw lt no _ => ((sel j q h).1.low tw lt no).special

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.selection
