import Reservations.DonorAdvancePlane
import Reservations.ZeroNextROrder

/-! # §13. Apply the seven-row obstruction to two doubled low ordinary endpoints. -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical DonorGeometry
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2500000

variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j k i : J} {b : Bool} {p : D.SinglePair j} {q : D.SinglePair k}

theorem companion (e : Edge p q i b) (lt : D.ht q.i < D.ht i)
    (tw : twice D (row p)) :
    D.IsoLowSlot (D.ht i) (D.value q.i q.b + D.mark i) := by
  obtain ⟨m,h⟩ := tw
  obtain ⟨u,d,lo,eq⟩ := h (!b)
  have same := D.inj (D.unique_top (D.repr_top _ _ lo eq)
    (D.repr_top _ _ lt (e.left.trans (add_comm _ _))))
  subst m
  exact ⟨u,d,lo,by
    rw [←cancel_right e.left,←D.partner i b,←add_assoc,add_assoc (row p),
      double_zero,add_zero]
    exact cancel_left eq⟩

theorem no_upper_configuration [Fintype I] [Fintype J] {f : I → V × V} (hg : Represents f D.raw univ)
    (hh : D.Distinct) (e : Edge p q i b) (o : Ordinary p q i)
    (la : D.ht p.i < D.ht i) (lc : D.ht q.i < D.ht i)
    (tw : twice D (row p)) (other : twice D (row q) ∨
      D.mark i = D.mark p.i + D.value q.i (!q.b)) : False := by
  apply no_upper_plane hg hh e.same e.slot e.left o.apart la lc (companion e lc tw)
  exact other.imp_left (companion e.flip la)

theorem no_double_low [Fintype I] [Fintype J] {f : I → V × V} (hg : Represents f D.raw univ)
    (reg : D.Regular) (hh : D.Distinct) (e : Edge p q i b) (o : Ordinary p q i)
    (lo : low p) (lo' : low q) (tw : twice D (row p)) (tw' : twice D (row q)) : False :=
  no_upper_configuration hg hh e o (of_decide_eq_true (RSingle.up_low reg hh e.flip o.flip lo' lo))
    (of_decide_eq_true (RSingle.up_low reg hh e o lo lo')) tw (.inl tw')

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.no_double_low
