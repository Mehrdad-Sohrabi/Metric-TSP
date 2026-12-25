import Reservations.TransferZeroSparse

/-!
# The singleton cut at a type-zero owner

Each represented neighbor can reach one or both pivot slots, either
directly or by one more represented edge. For either pivot, at most
two neighbors can do so. Indeed deleting the center and a third
neighbor leaves each of the other two routes intact, contradicting
the three-neighbor obstruction. Triangle-freeness is what makes the
short indirect routes survive this deletion.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {M j k i : J} {b : Bool} {K : Finset J} {Z : D.Family}

variable {u v x y : J} {R : Display V A}

theorem adj_top (h : adj D u v) (l : level D u = D.ht M) :
    level D v = D.ht M := by
  obtain ⟨_,e⟩ := h
  exact e.1.trans l

theorem adj_ne_self (h : adj D u v) : u ≠ v := fun e => not_loop D _ (e ▸ h)

theorem adj_neighbor (h : adj D u v) : neighbor D (D.mark u) (D.mark v) := by
  obtain ⟨_,e⟩ := h
  exact linked_of e.2

theorem adj_arc (ch : Chart D M R) (reg : D.Regular) (hh : D.Distinct)
    (h : adj D u v) (l : level D u = D.ht M) :
    Arc R (D.test (D.ht M)) (D.mark u) (D.mark v) := by
  have t : TopRow D M (D.mark u) := .inl ⟨u,rfl,l⟩
  have s : TopRow D M (D.mark v) := .inl ⟨v,rfl,adj_top h l⟩
  have rows : ∀ a ∈ ({D.mark u,D.mark v} : Finset A), TopRow D M a := by
    intro a ha
    rcases mem_insert.mp ha with rfl|r
    · exact t
    rw [mem_singleton.mp r]
    exact s
  exact induce reg hh ch rows (by simp) (by simp) (adj_neighbor h)

def via (D : System I J A) (M j : J) (b : Bool) (k : J) :=
  adj D j k ∧ (Uses D M k b ∨ ∃ i, adj D k i ∧ Uses D M i b)

theorem keeps_route (reg : D.Regular) (hh : D.Distinct) (ch : Chart D M R)
    (z : zeroOwner D j) (l : level D j = D.ht M)
    (r : via D M j b k) (h : adj D j i) (ne : k ≠ i) :
    Join R (D.test (D.ht M)) (D.mark j) (D.mark i) (D.mark k) (D.value M b) := by
  obtain ⟨jk,route⟩ := r
  have kj := hh.inj.ne (adj_ne_self jk).symm
  have ki := hh.inj.ne ne
  rcases route with direct|⟨u,ku,hu⟩
  · exact (ch.spoke reg hh direct).reverse.joins kj ki (hh.sep _ _ _).symm (hh.sep _ _ _).symm
  have uj : u ≠ j := by
    intro e
    subst u
    obtain ⟨t,f,lt,eq⟩ := hu
    exact z.1 ⟨M,t,b,f,lt,eq⟩
  have ui : u ≠ i := by
    intro e
    subst u
    exact triangle hh _ _ _ (adj_neighbor jk) (adj_neighbor ku) (adj_neighbor (adj_symm h))
  exact ((adj_arc ch reg hh ku (adj_top jk l)).joins kj ki (hh.inj.ne uj) (hh.inj.ne ui)).trans
    ((ch.spoke reg hh hu).reverse.joins (hh.inj.ne uj) (hh.inj.ne ui)
      (hh.sep _ _ _).symm (hh.sep _ _ _).symm)

theorem via_two (reg : D.Regular) (hh : D.Distinct) (ch : Chart D M R)
    (z : zeroOwner D j) (l : level D j = D.ht M) (b : Bool) :
    (univ.filter (via D M j b)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,x,c,ha,hx,hc,ax,ac,xc⟩ := two_lt_card_iff.mp bad
  have ua := (mem_filter.mp ha).2
  have ux := (mem_filter.mp hx).2
  have uc := (mem_filter.mp hc).2
  exact fork ch.clean (adj_arc ch reg hh ua.1 l) (adj_arc ch reg hh ux.1 l)
    (adj_arc ch reg hh uc.1 l) (hh.inj.ne ax) (hh.inj.ne xc) (hh.inj.ne ac)
    ((keeps_route reg hh ch z l ux ua.1 ax.symm).trans (keeps_route reg hh ch z l uc ua.1 ac.symm).symm)
    ((keeps_route reg hh ch z l ua ux.1 ax).trans (keeps_route reg hh ch z l uc ux.1 xc.symm).symm)
    ((keeps_route reg hh ch z l ua uc.1 ac).trans (keeps_route reg hh ch z l ux uc.1 xc).symm)


end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.via_two
