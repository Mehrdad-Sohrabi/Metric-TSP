import Reservations.TransferPathFork
import Reservations.TransferPathFacts
import Reservations.TransferMassThree
import Reservations.TransferJointGeometry

/-!
# The cographic chart with both leading slots

Each adjacency in the support joins two represented marks. Marked
top vertices in the support use opposite sides when they are adjacent.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Paths
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {R : Display V A} {p : Mask A} {a b c d e u v : A}

variable [Fintype J] {M i j k : J} {b : Bool} {Z : D.Family}

structure Chart (D : System I J A) (M : J) (R : Display V A) : Prop where
  clean : Clean R
  marks : ∀ j, level D j = D.ht M → D.mark j ∈ R.rows
  slots : ∀ i, D.ht i ≤ D.ht M → ∀ b, D.value i b ∈ R.rows

theorem chart_full [Fintype I] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ) (M : J) :
    ∃ W : Type, ∃ R : Display W A, Chart D M R := by
  letI : Nonempty I := ⟨D.slot M true⟩
  let d : J → Bool := fun _ => false
  have hp := hg.project (D.project d (D.ht M)) (D.project_generated d (D.ht M))
  have occ (a) (ha : a ∈ D.projectedSet d (D.ht M)) :
      ∃ e ∈ Cover.CycleTree.remain D.raw (D.project d (D.ht M)), (D.project d (D.ht M) ∘ D.raw) e = a := by
    obtain ⟨nz,i,h⟩ := D.projected_mem.mp ha
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun z => nz (h.symm.trans z)⟩,h⟩
  obtain ⟨W,R,eq⟩ := display_of_rows hp _ occ
  refine ⟨W,R,?_,?_,?_⟩
  · intro a ha
    rw [eq] at ha
    exact (D.projected_mem.mp ha).1
  · intro j e
    rw [eq,D.projected_mem,← e]
    have t := D.height_top reg (hh.nz j)
    exact ⟨hh.nz _,D.mark_present d (D.lower_top t (D.mark_lower j)) t.1⟩
  · intro i hi b
    rw [eq,D.projected_mem]
    exact ⟨D.slot_neP _ _,D.slot_present d hi b⟩

def Uses (D : System I J A) (M j : J) (b : Bool) :=
  ∃ t e, D.ht t < D.ht M ∧ D.mark j = D.value M b + D.value t e

theorem Uses.top (h : Uses D M j b) : D.Top (D.ht M) (D.mark j) := by
  obtain ⟨t,e,l,eq⟩ := h
  exact D.repr_top _ _ l eq

theorem Uses.lvl (h : Uses D M j b) (reg : D.Regular) (hh : D.Distinct) :
    level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz _)) h.top

namespace Chart
variable (ch : Chart D M R) (reg : D.Regular) (hh : D.Distinct)
include ch reg hh

theorem spoke (h : Uses D M j b) :
    Arc R (D.test (D.ht M)) (D.value M b) (D.mark j) := by
  refine ⟨⟨ch.slots _ le_rfl _,(D.top _ _).2⟩,⟨ch.marks _ (h.lvl reg hh),h.top.2⟩,
    ?_,(hh.sep _ _ _).symm⟩
  obtain ⟨t,e,lt,eq⟩ := h
  rw [add_comm,cancel_left eq]
  exact ch.slots _ lt.le _

theorem edge {c : Bool} (hj : Uses D M j b) (hk : Uses D M k c) (e : linked D j k) :
    Arc R (D.test (D.ht M)) (D.mark j) (D.mark k) := by
  have ne : j ≠ k := fun he => linked_irrefl D _ (he ▸ e)
  refine ⟨(ch.spoke reg hh hj).dst,(ch.spoke reg hh hk).dst,?_,fun h => ne (hh.inj h)⟩
  obtain ⟨i,d,eq⟩ := linked_repr e
  have lo := shared_below reg hh eq ((hk.lvl reg hh).trans (hj.lvl reg hh).symm)
  rw [cancel_left eq]
  exact ch.slots _ (lo.le.trans_eq (hj.lvl reg hh)) _

end Chart

end Reservations.Selection.System.Transfer.Paths


namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Paths Classical
set_option maxHeartbeats 1100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i M : J} {b : Bool}

theorem Adj.symm (h : Adj Z j k) : Adj Z k j := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,by rw [demand_symm];exact he⟩

theorem Adj.facts (h : Adj Z j k) :
    shared Z j k ∧ level D j = level D k ∧ linked D j k := by
  obtain ⟨⟨i,b⟩,e⟩ := h
  unfold demand at e
  split at e
  next y =>
    have pos : 0 < mass Z j k i b := by dsimp at e;linarith
    obtain ⟨tie,eq⟩ := mass_link pos
    exact ⟨y,tie.symm,linked_of eq⟩
  exact (lt_irrefl _ e).elim

theorem Adj.link (h : Adj Z j k) : linked D j k := h.facts.2.2
theorem Adj.ne (h : Adj Z j k) : j ≠ k := fun e => linked_irrefl D _ (e ▸ h.link)

theorem Adj.first (h : Adj Z j k) : ∃ M b, Uses D M j b := by
  have code := h.facts.1.1
  cases eq : Z j with
  | empty n => exact False.elim (by rw [eq] at code; simp [code_empty] at code)
  | single p => exact ⟨p.k,p.c,p.i,p.b,p.earlier,p.pair.trans (add_comm _ _)⟩
  | double r => exact False.elim (by have := code_double r; rw [eq] at code;omega)

theorem Adj.next (h : Adj Z j k) (reg : D.Regular) (hh : D.Distinct)
    (hj : Uses D M j b) : Uses D M k (!b) := by
  obtain ⟨N,c,hk⟩ := h.symm.first
  have same : M = N := D.inj ((hj.lvl reg hh).symm.trans (h.facts.2.1.trans (hk.lvl reg hh)))
  subst N
  obtain ⟨i,d,e⟩ := h.link
  obtain ⟨u,x,hu,eu⟩ := hj
  obtain ⟨v,y,hv,ev⟩ := hk
  have opp := Joint.opposed hh e rfl eu ev
  exact ⟨v,y,hv,by rw [← opp];exact ev⟩

end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.Adj.next
