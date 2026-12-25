import Reservations.TransferPathSplit
import Reservations.TransferPathChart

/-!
# The induced sparsity inequality on a whole marked top

The top row vertices include both leading slots and every mark of
this level. Each induced adjacency is a triad, and the separation and
gluing lemmas apply directly.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Paths
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {R : Display V A} {p : Mask A} {a b c d e u v : A}

variable [Fintype J] {M : J} {K : Finset A}

def TopRow (D : System I J A) (M : J) (x : A) :=
  (∃ j, x = D.mark j ∧ level D j = D.ht M) ∨ ∃ b, x = D.value M b

def neighbor (D : System I J A) (a b : A) := D.slotRow (a + b)

theorem mirror (D : System I J A) (a b : A) (h : neighbor D a b) : neighbor D b a := by
  rw [neighbor,add_comm]
  exact h

theorem separate (D : System I J A) (a : A) : ¬neighbor D a a := by
  rintro ⟨j,d,e⟩
  exact D.slot_neP _ _ (e.symm.trans (double_zero _))

theorem triangle (hh : D.Distinct) (a b c : A) (x : neighbor D a b) (y : neighbor D b c)
    (z : neighbor D c a) : False := by
  obtain ⟨i,s,h⟩ := x
  obtain ⟨j,t,g⟩ := y
  obtain ⟨k,r,e⟩ := z
  exact slot_add_slot_ne hh i j k s t r
    (by rw [← h,← g,← e,add_assoc,← add_assoc b,double_zero,zero_add,add_comm])

theorem TopRow.top (h : TopRow D M a) (reg : D.Regular) (hh : D.Distinct) :
    D.Top (D.ht M) a := by
  rcases h with ⟨j,rfl,e⟩|⟨b,rfl⟩
  · rw [← e]
    exact D.height_top reg (hh.nz _)
  exact D.top _ _

theorem TopRow.vertex (h : TopRow D M a) (reg : D.Regular) (hh : D.Distinct)
    (ch : Chart D M R) : Vertex R (D.test (D.ht M)) a := by
  refine ⟨?_,(h.top reg hh).2⟩
  rcases h with ⟨j,rfl,e⟩|⟨b,rfl⟩
  · exact ch.marks _ e
  exact ch.slots _ le_rfl _

variable (reg : D.Regular) (hh : D.Distinct) (ch : Chart D M R)
    (hk : ∀ a ∈ K, TopRow D M a)
include reg hh ch hk

theorem induce (ha : a ∈ K) (hb : b ∈ K) (e : neighbor D a b) :
    Arc R (D.test (D.ht M)) a b := by
  refine ⟨(hk _ ha).vertex reg hh ch,(hk _ hb).vertex reg hh ch,?_,
    fun t => separate D _ (t ▸ e)⟩
  obtain ⟨i,d,eq⟩ := e
  have low : D.Below (D.ht M + 1) (D.value i d) := by
    rw [← eq]
    exact D.below_add ((hk _ ha).top reg hh).1 ((hk _ hb).top reg hh).1
  rw [eq]
  exact ch.slots i (Nat.le_of_lt_succ (D.lower_top (D.top _ _) low)) d

theorem connected (no : ¬Nonempty (Density.Separation (neighbor D) K))
    (hu : u ∈ K) (hv : v ∈ K) (e : neighbor D u v) (ha : a ∈ K) (hb : b ∈ K)
    (au : a ≠ u) (av : a ≠ v) (bu : b ≠ u) (bv : b ≠ v) :
    Join R (D.test (D.ht M)) u v a b := by
  intro f keep
  have same (x : A) (hx : x ∈ K) (y : A) (hy : y ∈ K) (xy : neighbor D x y) :=
    keep (induce reg hh ch hk hx hy xy)
  exact ⟨fun fa => by
    by_contra fb
    exact no ⟨⟨u,v,f,hu,hv,e,same,⟨a,ha,au,av,fa⟩,⟨b,hb,bu,bv,fb⟩⟩⟩,
    fun fb => by
      by_contra fa
      exact no ⟨⟨u,v,f,hu,hv,e,same,⟨b,hb,bu,bv,fb⟩,⟨a,ha,au,av,fa⟩⟩⟩⟩

theorem low_degree (no : ¬Nonempty (Density.Separation (neighbor D) K))
    (u : A) (hu : u ∈ K) : (K.filter (neighbor D u)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp bad
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  have x := induce reg hh ch hk hu ha xa
  have y := induce reg hh ch hk hu hb xb
  have z := induce reg hh ch hk hu hc xc
  exact fork ch.clean x y z ab bc ac
    (connected reg hh ch hk no hu ha xa hb hc y.ne.symm ab.symm z.ne.symm ac.symm)
    (connected reg hh ch hk no hu hb xb ha hc x.ne.symm ab z.ne.symm bc.symm)
    (connected reg hh ch hk no hu hc xc ha hb x.ne.symm ac y.ne.symm bc)

theorem density (n : 2 ≤ K.card) : (Density.arcs (neighbor D) K).card + 4 ≤ 3 * K.card := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases split : Nonempty (Density.Separation (neighbor D) K)
    · exact Density.split_step split.some (mirror D) (separate D)
        (fun L sub => ih L sub (fun x h => hk x (sub.1 h)))
    exact Density.base (mirror D) (separate D) (triangle hh) (low_degree reg hh ch hk split) n

omit ch hk in
theorem sparse [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (M : J) (K : Finset A) (hk : ∀ a ∈ K, TopRow D M a)
    (n : 2 ≤ K.card) :
    ((K ×ˢ K).filter (fun r => D.slotRow (r.1+r.2))).card + 4 ≤ 3*K.card := by
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  exact density reg hh ch hk n

end Reservations.Selection.System.Transfer.Paths

#print axioms Reservations.Selection.System.Transfer.Paths.sparse
