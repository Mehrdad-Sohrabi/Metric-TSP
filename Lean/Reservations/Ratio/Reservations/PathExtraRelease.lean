import Reservations.PathDecision

/-!
# Section 6.3, further successor reservations on a block after a bypass

This release uses all labels to the successor. It is admissible when
the present cut is even and no existing rule is disturbed. It works
on a bypass response as well as on the original tree, preserving the
unmarked forest, the earlier-edge multiset and every other reservation.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
  {U V W Y : Piece n} {e b : Label q.final.card}

def simpleRule (P : PriceRun S B) (U V : Piece n) (e : Label q.final.card) : Rule n :=
  ⟨U,betweenEdges U V,P.labels e⟩

def releaseValue (P : PriceRun S B) (U V : Piece n) (e : Label q.final.card) : ℝ :=
  c (P.labels e) - Rule.fee c x (P.simpleRule U V e)

namespace Decision

structure May (D : P.Decision A G J) (U V : Piece n) (e : Label q.final.card) : Prop where
  here : U ∈ J ∩ q.ordinary
  there : V ∈ J
  charged : e ∈ D.pay
  ends : Sym2.map q.U e = s(U,V)
  parity : Even (crossings U (G+D.kit.1))
  silent : ∀ r ∈ D.kit.2, P.labels e ∉ cutEdges r.shore

variable {D : P.Decision A G J}

namespace May
variable (h : D.May U V e)

theorem tree (h : D.May U V e) : e ∈ q.portion P.tree J :=
  (mem_sdiff.mp (D.charged h.charged)).1

include h in
theorem adjacent : (q.indexed P.tree).Adj U V := by
  have ht := (mem_inter.mp h.tree).1
  have he := h.ends
  clear h
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact q.adj_of_mem P.search.sub ht
    exact (q.adj_of_mem P.search.sub ht).symm

include h in
theorem local_label (hj : J ∈ q.blocks.blocks) : P.labels e ∈ betweenEdges U V :=
  (P.atTree hj).label_pair h.tree h.ends

def left (D : P.Decision A G J) (e) :=
  copies (D.pay.erase e) P.labels + copies D.free D.index

def result (D : P.Decision A G J) (U V : Piece n) (e : Label q.final.card) : Kit n :=
  (left D e,P.simpleRule U V e ::ₘ D.kit.2)

include h in
theorem split : {P.labels e} + left D e = D.kit.1 := by
  rw [D.split,left,← add_assoc,copies_as_sum,copies_as_sum D.pay,add_sum_erase _ (fun e => ({P.labels e} : Edges n)) h.charged]

include h in
theorem keep {a} (ha : a ∈ left D e) : a ∈ D.kit.1 := by
  rw [← h.split]
  exact Multiset.mem_add.mpr (.inr ha)

include h in
theorem previous {Z} (hz : P.labels e ∉ cutEdges Z) :
    crossings Z (G+D.kit.1) = crossings Z (G+left D e) := by
  rw [← h.split,Route.crossed,Route.crossed,Route.crossed,
    Route.quiet (G:={P.labels e}) (by simpa using hz),zero_add]

include h in
theorem odd (hj : J ∈ q.blocks.blocks) : Odd (crossings U (G+left D e)) := by
  have ht := h.parity
  have hV := q.final_sub (q.blocks.sub _ hj h.there)
  have hU := q.final_sub (q.blocks.sub _ hj (mem_inter.mp h.here).1)
  have hc := incident (R.children_disjoint hU hV h.adjacent.ne) (h.local_label hj)
  have hi : crossings U {P.labels e} = 1 := by simp [crossings,Multiset.filter_singleton,hc]
  rw [← h.split,← add_assoc,add_right_comm,Route.crossed,hi,Nat.even_add_one] at ht
  exact Nat.not_even_iff_odd.mp ht

include h in
theorem valid (hj : J ∈ q.blocks.blocks) : q.BlockKit J G (result D U V e) := by
  refine ⟨⟨fun _ ha => D.valid.clean.1 _ (h.keep ha),?_⟩,?_,
    fun _ ha => D.valid.location _ (h.keep ha),?_,?_⟩
  · intro r hr
    rcases Multiset.mem_cons.mp hr with rfl|hr
    · exact (P.atTree hj).safe h.tree
    exact D.valid.clean.2 _ hr
  · intro r hr
    rcases Multiset.mem_cons.mp hr with rfl|hr
    · exact h.odd hj
    change Odd (crossings r.shore (G+left D e))
    rw [← h.previous (h.silent r hr)]
    exact D.valid.odd _ hr
  · intro r hr
    rcases Multiset.mem_cons.mp hr with rfl|hr
    · exact mem_inter.mp h.here
    exact D.valid.witness r hr
  intro F hp hf
  refine D.valid.connect F ⟨?_,fun r hr => hp.2 _ (Multiset.mem_cons.mpr (.inr hr))⟩ hf
  intro a ha
  rw [← h.split] at ha
  rcases Multiset.mem_add.mp ha with ha|ha
  · rw [Multiset.mem_singleton.mp ha]
    rcases hp.2 _ (Multiset.mem_cons_self _ _) with h₁|⟨b,hb,h₂⟩
    · exact h₁
    have hu := hf _ (mem_inter.mp h.here).1
    have hv := hf _ h.there
    exact hu.between hv (h.local_label hj) (hu.equal hv hb h₂)
  exact hp.1 a ha

def reserve (hj : J ∈ q.blocks.blocks) (h : D.May U V e) : P.Decision A G J where
  kit := result D U V e
  pay := D.pay.erase e
  free := D.free
  index := D.index
  valid := h.valid hj
  split := rfl
  charged := (erase_subset _ _).trans D.charged
  sub := D.sub
  forest := D.forest
  belongs := D.belongs
  active := D.active
  change := D.change
  single := D.single

theorem credit (hj : J ∈ q.blocks.blocks) (h : D.May U V e) :
    P.credit J (reserve hj h).kit = P.credit J D.kit + P.releaseValue U V e := by
  change P.credit J (result D U V e) = _
  simp only [PriceRun.credit,releaseValue,result,Route.charge_eq,Multiset.map_cons,Multiset.sum_cons]
  rw [← h.split,cost_add,show cost c {P.labels e} = c (P.labels e) by simp [cost]]
  ring

end May
end Decision
end Reservations.Bands.Region.Schedule.PriceRun
