import CloudCoverSplit
import CloudCoverNumber
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A printed split column determines its mathematical wall. The endpoints
are fixed by the two directions; knowing the true side inside their common
head determines the complementary side. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Flex SmallCut Laminar
open Classical Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 230000
set_option maxRecDepth 8300
variable {n m : ℕ} {L : Family n}
  {heads : Fin m → Heads L} {labels : Fin m → Finset (Label n)}
  {r : Fin n} {D : Diagram (offer r heads labels) L.cells}

theorem wall_ext {x y : Special D} (hd : x.dir = y.dir)
    (ha : x.arm = y.arm) (hs : x.side true = y.side true) : x = y := by
  have hq : x.q = y.q := (x.owner false).symm.trans (hd.symm ▸ y.owner false)
  cases x with
  | mk q w side inside cover separate tree dir owner head ends other adj rev arm ain aout =>
    cases y with
    | mk q' w' side' inside' cover' separate' tree' dir' owner' head' ends' other' adj' rev' arm' ain' aout' =>
      dsimp only at hd ha hs hq
      subst q' dir' arm'
      have hw : w = w' := Subtype.ext ((head false).trans (head' false).symm)
      have he : ends = ends' := funext fun b => Subtype.ext ((other b).trans (other' b).symm)
      subst w' ends'
      have hside : side = side' := by
        funext b
        cases b
        · ext z
          constructor
          · intro hz
            rcases cover' z (inside false z hz) with hy|hy
            · exact hy
            exact (Set.disjoint_left.mp separate (hs.symm ▸ hy) hz).elim
          · intro hz
            rcases cover z (inside' false z hz) with hy|hy
            · exact hy
            exact (Set.disjoint_left.mp separate' (hs ▸ hy) hz).elim
        · exact hs
      subst side'
      rfl

theorem placed_wall_eq {x y : Placed D} {S S' : Cell}
    (hx : x.represents S) (hy : y.represents S') {d : Dir (Fin m) → ℕ} {u : L.Node → ℕ}
    (hd : Function.Injective d) (he : x.proposal d u S = y.proposal d u S') :
    x.wall = y.wall := by
  have hss : S = S' := congrArg (fun v : Proposal => v.2.1) he
  subst S'
  have hv (b : Bool) : x.voucher d b = y.voucher d b := by
    cases b
    · exact congrArg (fun v : Proposal => v.2.2.1) he
    · exact congrArg (fun v : Proposal => v.2.2.2) he
  apply wall_ext
  · exact funext fun b => hd (congrArg Prod.fst (hv b))
  · funext b v
    apply plainPair_inj n
    cases v
    · exact congrArg (fun z : Voucher => z.2.1) (hv b)
    · exact congrArg (fun z : Voucher => z.2.2) (hv b)
  ext z
  constructor
  · intro hz
    obtain ⟨v,_,rfl⟩ := Family.mem_lift.mp (x.wall.inside true z hz)
    exact (hy v).mp ((hx v).mpr hz)
  · intro hz
    obtain ⟨v,_,rfl⟩ := Family.mem_lift.mp (y.wall.inside true z hz)
    exact (hx v).mp ((hy v).mpr hz)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.placed_wall_eq
