import Reservations.QTurnPayment
/-! # §13. All three payment rules use disjoint types of owners -/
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

namespace Turning
open RSingle

def total (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  max (paid Z raw j k) (ticket D (joined Z) j k)

theorem versus (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (total Z raw) j k ≤ adjusted Z (paid Z raw) j k :=
  sub_le_sub_left (add_le_add (le_max_left ..) (le_max_left ..)) _

theorem compared (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (total Z raw) j k ≤ adjusted Z (credits Z raw) j k :=
  (versus ..).trans (after_paid ..)

theorem joint (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (total Z raw) j k ≤ adjusted Z (ticket D (joined Z)) j k :=
  sub_le_sub_left (add_le_add (le_max_right ..) (le_max_right ..)) _

theorem use_new (hp : Z j = .single p) (h : Kind p) :
    total Z raw j k = ticket D (joined Z) j k := by
  have off : ¬Eligible p := fun a => a.2.2.1 h.1.2
  have no : ¬Receives Z j k := by
    rintro ⟨q,hq,g,_⟩
    obtain rfl := Profile.single.inj (hp.symm.trans hq)
    exact h.2 g.2.1
  rw [total,paid,RSingle.none hp off,add_zero,credits,bonus,ite_eq_right no,add_zero]
  exact max_eq_right (ticks_mono fun _ _ z => .inl z)

theorem original (hp : Z j = .single p) (no : ¬ Kind p) :
    total Z raw j k = paid Z raw j k := by
  apply max_eq_left
  refine le_trans ?_ (le_add_of_nonneg_right (taken_nn ..))
  refine le_trans ?_ (le_add_of_nonneg_right (bonus_nn ..))
  apply ticks_mono
  rintro _ _ (z|⟨q,hq,g,_⟩)
  · exact z
  obtain rfl := Profile.single.inj (hp.symm.trans hq)
  exact (no g).elim

theorem same_count (hp : Z j = .single p) (h : Kind p) :
    Isolated.revise Z (raised Z raw) j = Isolated.revise Z (changeAt Z raw) j :=
  (RSingle.off hp (fun a => a.2.2.1 h.1.2)).trans (unchanged hp (fun a => h.2 a.2.1))

include reg hh
theorem joint_splits [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw) :
    Splits Z (Isolated.revise Z (raised Z raw)) (total Z raw) := by
  have first := payments reg hh hg pre
  have second := (envelopes reg hh pre).splits
  constructor
  · intro j k a
    exact (first.nn a).trans (le_max_left ..)
  · intro j k a
    obtain ⟨p,hp⟩ := a.is_single
    by_cases t : Kind p
    · rw [use_new hp t]
      simpa only [surplus,local_single _ p hp,same_count hp t] using second.one a
    rw [original hp t]
    exact first.one a
  · intro j k l a c ne
    obtain ⟨p,hp⟩ := a.is_single
    by_cases t : Kind p
    · rw [use_new hp t,use_new hp t]
      simpa only [surplus,local_single _ p hp,same_count hp t] using second.two a c ne
    rw [original hp t,original hp t]
    exact first.two a c ne

end Turning
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Turning.joint_splits
