import Reservations.Incidence

/-! Deterministic orders for labels and cells. -/
noncomputable section
namespace Reservations.Incidence
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 740000
variable {n : ℕ}

def edgeCode : Label n → Fin n ×ₗ Fin n :=
  Sym2.lift ⟨fun u v => toLex (min u v,max u v),fun a b => by dsimp only; rw [min_comm,max_comm]⟩

theorem edgeCode_inj : Function.Injective (@edgeCode n) := by
  intro e f
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ u v =>
      change toLex (min a b,max a b) = toLex (min u v,max u v) → s(a,b) = s(u,v)
      have stable (x y : Fin n) : s(min x y,max x y) = s(x,y) := by
        rcases le_total x y with p|p
        · rw [min_eq_left p,max_eq_right p]
        rw [min_eq_right p,max_eq_left p,Sym2.eq_swap]
      intro eq
      have r := congrArg (fun z : Fin n ×ₗ Fin n => s((ofLex z).1,(ofLex z).2)) eq
      exact (stable a b).symm.trans (r.trans (stable u v))

def pieceIndex (U : Finset (Fin n)) : ℕ :=
  if h : U.Nonempty then (U.min' h).val else n

theorem pieceIndex_eq {U V : Finset (Fin n)} (a : U.Nonempty) (b : V.Nonempty)
    (same : pieceIndex U = pieceIndex V) : ¬ Disjoint U V := by
  rw [pieceIndex,pieceIndex,dite_eq_left a,dite_eq_left b] at same
  have eq := Fin.ext same
  exact fun h => disjoint_left.mp h (U.min'_mem a) (eq.symm ▸ V.min'_mem b)

end Reservations.Incidence
#print axioms Reservations.Incidence.edgeCode_inj
#print axioms Reservations.Incidence.pieceIndex_eq
