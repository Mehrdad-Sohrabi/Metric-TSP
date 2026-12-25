import Reservations.DonorAdvanceTally
import Reservations.DonorAdvanceOrdinary
import Reservations.DonorAdvanceIncidence

/-! # §13. The second triple exclusion for an unpaired low double

At the unique endpoint a positive upper sign can also force a
rebate. The exception in the mixed-edge calculation entails a
paired opposite endpoint, which is impossible here.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel
  SharedBits PartnerCharge LowerPanel LowerPanel.Joint
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {B : ResidualPair D (row p)} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (atB : FirstAt B q i b) (good : Boost p)

include reg hh hp hq e o one rq atB good

theorem strong_mem (ev : remainder Z (HighRebate.omitted Z) j k i b x s)
    (out : ¬ primaryPanel B x s) : strongPanel B x s := by
  obtain ⟨top,up,h⟩ := edge_mem reg hh hp hq e o one rq atB ev out
  refine ⟨top,up,?_⟩
  unfold strong
  apply ite_eq_left
  refine ⟨h,?_⟩
  change ¬(x (D.value p.i p.b) + x (D.value B.t B.e) = 0 ∧ x (D.mark p.i) = 0 ∧
    decide (s p.k = p.c) = false ∧ decide (s p.i = p.b) = true ∧ x (D.mark B.t) ≠ 0)
  rw [atB.lower,atB.flag]
  rintro ⟨eq,zero,neg,pos,nz⟩
  have n := e.left
  rw [row] at n
  have m := congrArg x (cancel_right n.symm).symm
  change x (D.mark p.k) = _ at m
  have E := ev.1.2.1
  rw [map_add,map_add,E.2.2.2.2.1,add_zero,add_comm,eq] at m
  have hit : Isolated.activeTriple q p.i i p.b b x s := by
    refine ⟨by rw [←e.same]; exact m,zero,E.2.2.2.1,?_⟩
    rw [evenSigns,←e.same,←e.opposite,neg,pos,decide_eq_true E.2.2.2.2.2]
    decide
  rcases HighRebate.locate reg hh hq hp e.flip o.flip rq (.inr good.2.1) ev.flip hit with v|v
  · rcases v.2 with t|t
    · exact one t
    exact good.2.2 t.2.2.1.2
  exact nz v.1.2.1

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.strong_mem
