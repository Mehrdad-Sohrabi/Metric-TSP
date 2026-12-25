import Reservations.PathSoftOwner
import Reservations.SoftTodayAccounts
import Reservations.PathBlockLabels

/-!
# Soft fees before the selection

Use the same designation rule independently of the selected set.
Only the conflict graph used for the optimization excludes hard edges.
Two different inward targets would each have to be visited first.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical SimpleGraph RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

namespace Candidates
variable {V : Type} [Fintype V] [DecidableEq V] [Soft.TieBreaker V] {G H : SimpleGraph V}
    {J W : Finset V} {p t : V → V} {i j k : V}

def eligibleTarget (G : SimpleGraph V) (J : Finset V) (p : V → V) (i j : V) :=
  j ∈ J ∧ G.Adj i j ∧ j ≠ p i

def inner (G H : SimpleGraph V) (J : Finset V) (p : V → V) (i j : V) :=
  ∀ z, eligibleTarget G J p i z → ∀ B, connectedOn H B → i ∈ B → j ∈ B → z ∈ B

def liable (G H : SimpleGraph V) (J : Finset V) (p : V → V) (i j : V) :=
  ¬H.Adj i j ∧ eligibleTarget G J p i j ∧ inner G H J p i j ∧
    (¬inner G H J p j i ∨ Soft.TieBreaker.before i j)

theorem opposite (l : liable G H J p i j) (r : liable G H J p j i) : False :=
  Soft.TieBreaker.asymm (l.2.2.2.resolve_left (not_not.mpr r.2.2.1))
    (r.2.2.2.resolve_left (not_not.mpr l.2.2.1))

theorem one_fee (hc : connectedOn H J) (hi : i ∈ J)
    (l : liable G H J p i j) (r : liable G H J p i k) : j = k := by
  by_contra ne
  have ij := l.2.1.2.1.ne
  have ik := r.2.1.2.1.ne
  have forbid {u v} (a : liable G H J p i u) (b : liable G H J p i v) (uv : u ≠ v)
      (h : (remaining H (J.erase v)).Reachable i u) : False := by
    have hi' : i ∈ J.erase v := mem_erase.mpr ⟨b.2.1.2.1.ne,hi⟩
    obtain ⟨S,hs,hiS,huS,conn⟩ := reachable_set hi' (mem_erase.mpr ⟨uv,a.2.1.1⟩) h
    exact (mem_erase.mp (hs (a.2.2.1 _ b.2.1 S conn hiS huS))).1 rfl
  let f (z u) := z ∈ J.erase u ∧ (remaining H (J.erase u)).Reachable i z
  have done : f j j ∧ f j k := by
    refine propagate_reachable (hc _ hi _ l.2.1.1) (fun z => f z j ∧ f z k)
      ⟨⟨mem_erase.mpr ⟨ij,hi⟩,.refl _⟩,⟨mem_erase.mpr ⟨ik,hi⟩,.refl _⟩⟩ ?_
    intro x y h e
    have step {u} (a : f x u) (hy : y ≠ u) : f y u := by
      have b : y ∈ J.erase u := mem_erase.mpr ⟨hy,e.2.2⟩
      exact ⟨b,a.2.trans (Adj.reachable (show (remaining H (J.erase u)).Adj x y from
        ⟨e.1,a.1,b⟩))⟩
    refine ⟨step h.1 ?_,step h.2 ?_⟩
    · rintro rfl
      exact forbid l r ne (step h.2 ne).2
    rintro rfl
    exact forbid r l (Ne.symm ne) (step h.1 (Ne.symm ne)).2
  exact (mem_erase.mp done.1.1).1 rfl

end Candidates
end Reservations.Bands.Residual

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Search
open Paths.Polygon.Problem
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {U V : Piece n} {T K : Labels q.final.card} {l : Label q.final.card → Label n}

namespace Indexing
variable (I : q.Indexing)

theorem on_tree (hu : U ∈ q.final) (hv : V ∈ q.final)
    (h : (q.indexed T).Adj U V) : I.key U V ∈ T := by
  obtain ⟨e,he,eq⟩ := OnTree.realizes h
  rw [I.key_of hu hv eq]
  exact he

theorem at_block (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (hv : V ∈ J)
    (h : R.graph.Adj U V) : I.key U V ∈ q.blockEdges J := by
  have hu' := q.blocks.sub _ hj hu
  have hv' := q.blocks.sub _ hj hv
  exact q.block_mem.mpr ⟨I.mem hu' hv' h,by rw [I.loc _ hu']; exact hu,by rw [I.loc _ hv'];exact hv⟩

variable (Q : Book q.F q.U) {stop : ℝ} (g : Prices q.F (Q.rate K stop) stop)
    {p t : Piece n → Piece n} (a : Candidates R.graph (q.indexed T) J W p t)
    (tree : q.OnTree T J l) (hb : Biconnected R.graph J)
    (ord : ∀ i ∈ W, i ∈ q.ordinary) (w : Piece n → ℝ)
    (live : ∀ i ∈ W, 0 ≤ w i ∧ w i ≤ 1 - q.loss i - pairSum x i (p i))
    (directed : ∀ i ∈ W, ∀ j ∈ W, i = p j → j ≠ p i)
    (prescribed : ∀ i ∈ W, ∀ j ∈ J, (q.indexed T).Adj i j → I.key i j ∈ K)

def localPrices (a : Candidates R.graph (q.indexed T) J W p t)
    (tree : q.OnTree T J l) (hb : Biconnected R.graph J)
    (ord : ∀ i ∈ W, i ∈ q.ordinary) (w : Piece n → ℝ)
    (live : ∀ i ∈ W, 0 ≤ w i ∧ w i ≤ 1 - q.loss i - pairSum x i (p i))
    (directed : ∀ i ∈ W, ∀ j ∈ W, i = p j → j ≠ p i)
    (prescribed : ∀ i ∈ W, ∀ j ∈ J, (q.indexed T).Adj i j → I.key i j ∈ K)
    (g : Prices q.F (Q.rate K stop) stop) : q.LocalPrices J W where
  I := I
  Q := Q
  H := q.indexed T
  K := K
  stop := stop
  g := g
  l := l
  p := p
  t := t
  own := Candidates.liable R.graph (q.indexed T) J p
  w := w
  block := tree.member
  cyclic := hb
  sub := q.indexed_le tree.sub
  tree := tree.connect
  system := a
  ordinary := ord
  live := live
  prescribed := prescribed
  labels := fun _ hi _ hj e => tree.label _ (I.on_tree (q.blocks.sub _ tree.member (a.sub hi))
    (q.blocks.sub _ tree.member hj) e)
  directed := directed
  soft := fun _ _ _ _ h => ⟨h.2.1.2.1,h.1⟩
  once := fun _ hi _ _ _ _ => Candidates.one_fee tree.connect (a.sub hi)
  coherent := fun _ _ _ _ => Candidates.opposite

end Indexing
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Residual.Candidates.one_fee
#print axioms Reservations.Bands.Region.Schedule.Indexing.localPrices
