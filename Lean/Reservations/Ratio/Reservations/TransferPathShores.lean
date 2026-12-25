import Reservations.TransferAssignment

/-!
# Separating the neighbors along a top row

An adjacency in the display is a three-edge cut. Orient its shore
toward one endpoint of the first row. All such shores at the same
row are linearly ordered. Deleting the defining rows of a cut,
the remaining adjacencies preserve the side of that cut.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Paths
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {R : Display V A} {p : Mask A} {a b c d e u v : A}


def Vertex (R : Display V A) (p : Mask A) (x : A) := x ∈ R.rows ∧ p x = 1

structure Arc (R : Display V A) (p : Mask A) (a b : A) : Prop where
  src : Vertex R p a
  dst : Vertex R p b
  mid : a+b ∈ R.rows
  ne : a ≠ b

def Lam (S T : Set V) := S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

def toward (z : V) (S : Set V) := {x | x ∈ S ↔ z ∈ S}

theorem across_twist {r : V × V} {S : Set V} (z : V) :
    across r (toward z S) ↔ across r S := by
  simp only [across,toward,Set.mem_ofPred_eq]
  grind only

theorem compared {r : V × V} {S T : Set V} (hs : across r S) (ht : across r T)
    (e : Lam S T) : toward r.1 S ⊆ toward r.1 T ∨ toward r.1 T ⊆ toward r.1 S := by
  by_contra! bad
  obtain ⟨x,xs,xt⟩ := Set.not_subset.mp bad.1
  obtain ⟨y,yt,ys⟩ := Set.not_subset.mp bad.2
  simp only [toward,Set.mem_ofPred_eq] at xs xt ys yt
  unfold across at hs ht
  rcases e with st|ts|dis
  · have l := @st x
    have r' := @st y
    have a := @st r.1
    have b := @st r.2
    grind only
  · have l := @ts x
    have r' := @ts y
    have a := @ts r.1
    have b := @ts r.2
    grind only
  have l := @Set.disjoint_left.mp dis x
  have r' := @Set.disjoint_left.mp dis y
  have a := @Set.disjoint_left.mp dis r.1
  have b := @Set.disjoint_left.mp dis r.2
  grind only

theorem sameSide {S T : Set V} (e : Lam S T) {z : V} {r s : V × V}
    (ar : across r T) (as' : across s T) (nr : ¬across r S) (ns : ¬across s S) :
    r.1 ∈ toward z S ↔ s.1 ∈ toward z S := by
  simp only [toward,Set.mem_ofPred_eq]
  suffices h : r.1 ∈ S ↔ s.1 ∈ S by rw [h]
  unfold across at *
  rcases e with st|ts|dis
  · have a := @st r.1
    have b := @st r.2
    have c := @st s.1
    have d := @st s.2
    grind only
  · have a := @ts r.1
    have b := @ts r.2
    have c := @ts s.1
    have d := @ts s.2
    grind only
  have a := @Set.disjoint_left.mp dis r.1
  have b := @Set.disjoint_left.mp dis r.2
  have c := @Set.disjoint_left.mp dis s.1
  have d := @Set.disjoint_left.mp dis s.2
  grind only

def Clean (R : Display V A) := ∀ a ∈ R.rows, a ≠ 0
namespace Arc
variable (arc : Arc R p a b)

include arc in
theorem reverse : Arc R p b a := ⟨arc.dst,arc.src,by rw [add_comm];exact arc.mid,arc.ne.symm⟩

include arc in
theorem cut : ∃ f : V → F, R.Triad p a (a+b) f ∧ ∀ x, f (R.rootAt x) = 0 := by
  have hi : a+(a+b) = b := by rw [← add_assoc,double_zero,zero_add]
  let w := fun x => atom a x + atom (a+b) x + atom b x
  have dep : rowSum R.rows w = 0 := by
    unfold w
    rw [rowSum_add,rowSum_add,rowSum_atom arc.src.1,rowSum_atom arc.mid,
        rowSum_atom arc.dst.1,hi,double_zero]
  obtain ⟨f,hf⟩ := (R.cuts _).mp dep
  have ht : R.Triad p a (a+b) f :=
    ⟨arc.src.1,arc.mid,by rw [hi];exact arc.dst.1,arc.src.2,
      by rw [map_add,arc.src.2,arc.dst.2,double_zero],
      fun h => arc.ne (add_right_cancel (h.trans (double_zero _).symm)),
      fun x hx => by rw [hi];exact hf x hx⟩
  exact ⟨R.orient f,ht.orient,R.orient_zero f⟩

def raw (arc : Arc R p a b) := {x | Classical.choose arc.cut x = 1}
def side (arc : Arc R p a b) := toward (R.edge a).1 arc.raw

include arc

theorem crossing {r : A} (hr : Vertex R p r) :
    across (R.edge r) arc.raw ↔ r = a ∨ r = b := by
  let f := Classical.choose arc.cut
  have bit : across (R.edge r) arc.raw ↔ R.slope f r = 1 := by
    change across (R.edge r) {x | f x = 1} ↔ _
    unfold across Display.slope Cover.CycleTree.diff
    simp only [Set.mem_ofPred_eq]
    rcases binary (f (R.edge r).1) with h|h <;>
      rcases binary (f (R.edge r).2) with k|k <;> rw [h,k] <;> decide
  have off : r ≠ a+b := by
    intro h
    have e := hr.2
    rw [h,map_add,arc.src.2,arc.dst.2,double_zero] at e
    exact zero_ne_one e
  have eq : R.slope f r = atom a r + atom (a+b) r + atom b r := by
    rw [(Classical.choose_spec arc.cut).1.eq r hr.1,← add_assoc,double_zero,zero_add]
  rw [bit,eq]
  by_cases h : r = a
  · simp [atom,h,arc.ne,show a ≠ a+b from h ▸ off]
  by_cases k : r = b <;> simp [atom,h,k,arc.ne.symm,off,show a ≠ 0 from fun e => one_ne_zero (arc.src.2.symm.trans (by rw [e,map_zero]))]

theorem laminar (cl : Clean R) (other : Arc R p c d) : Lam arc.raw other.raw :=
  (Classical.choose_spec arc.cut).1.laminar (Classical.choose_spec other.cut).1 cl
    (Classical.choose_spec arc.cut).2 (Classical.choose_spec other.cut).2

theorem linear (cl : Clean R) (other : Arc R p a c) :
    arc.side ⊆ other.side ∨ other.side ⊆ arc.side :=
  compared ((arc.crossing arc.src).mpr (.inl rfl)) ((other.crossing other.src).mpr (.inl rfl))
    (arc.laminar cl other)

theorem cross {r : A} (hr : Vertex R p r) :
    across (R.edge r) arc.side ↔ r = a ∨ r = b :=
  (across_twist _).trans (arc.crossing hr)

end Arc

end Reservations.Selection.System.Transfer.Paths

#print axioms Reservations.Selection.System.Transfer.Paths.Arc.linear
