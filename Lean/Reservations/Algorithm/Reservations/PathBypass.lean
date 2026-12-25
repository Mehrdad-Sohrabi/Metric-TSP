import Reservations.PathLocalKit

/-! # A single bypass for an obstructed test -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

variable {p t : Piece n}

theorem bypass_exists (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) :
    ∃ V ∈ J.erase U, ∃ W ∈ J.erase U, R.graph.Adj V W ∧
      (Exposure.remaining (q.indexed H) (J.erase U)).Reachable p V ∧
      (Exposure.remaining (q.indexed H) (J.erase U)).Reachable t W := by
  let M := Exposure.remaining (q.indexed H) (J.erase U)
  have hh := (mem_filter.mp hj).2.erase U a.inside
  have ne : M.Reachable p p ≠ M.Reachable p t :=
    fun h => a.separated ((iff_of_eq h).mp (.refl _))
  obtain ⟨V,hv,W,hw,he,hf⟩ := broken_edge hh a.flip.right.1 a.right.1 (f := M.Reachable p) ne
  rcases a.either tree.connect hv with h|h
  · exact ⟨V,hv,W,hw,he,h,(a.either tree.connect hw).resolve_left
      (fun h' => hf (propext (iff_of_true h h')))⟩
  have hn : ¬M.Reachable p V := fun h' => a.separated (h'.trans h.symm)
  exact ⟨W,hw,V,hv,he.symm,by_contra fun h' => hf (propext (iff_of_false hn h')),h⟩

def restEdges (H : Labels q.final.card) (U : Piece n) :=
  H.filter fun e => U ∉ Sym2.map q.U e

theorem rest_mem : e ∈ q.restEdges H U ↔ e ∈ H ∧ U ∉ Sym2.map q.U e := mem_filter

theorem rest_quiet (tree : q.OnTree H J l) (hu : U ∈ J) :
    crossings U (copies (q.restEdges H U) l) = 0 := by
  apply quiet
  intro i hi
  obtain ⟨e,h,rfl⟩ := mem_copies.mp hi
  exact mt (tree.touches (q.rest_mem.mp h).1 (q.final_sub (q.blocks.sub _ tree.member hu))).mp
    (q.rest_mem.mp h).2

theorem rest_agree (tree : q.OnTree H J l) (ha : Whole A J)
    (ok' : ∀ e ∈ q.restEdges H U, l e ∉ cutEdges A)
    (hr : (Exposure.remaining (q.indexed H) (J.erase U)).Reachable V W) : See A V = See A W := by
  refine propagate_reachable hr (fun Y => See A V = See A Y) rfl ?_
  intro X Y h he
  obtain ⟨e,he',eq⟩ := OnTree.realizes he.1
  have notin : U ∉ Sym2.map q.U e := by
    rw [eq,Sym2.mem_iff]
    exact not_or.mpr ⟨(mem_erase.mp he.2.1).1.symm,(mem_erase.mp he.2.2).1.symm⟩
  exact h.trans (tree.agree ha e he' eq (ok' _ (q.rest_mem.mpr ⟨he',notin⟩)))

structure Bypass (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n))
    (U : Piece n) where
  link : Label n
  place : Internal (J.erase U) link
  price : c link ≤ (Column.mu:ℝ)*R.price
  crosses : ∀ (A : Piece n) (l : Label q.final.card → Label n), q.OnTree H J l →
    Whole A J → (∀ e ∈ q.restEdges H U, l e ∉ cutEdges A) → link ∉ cutEdges A →
    ∀ v ∈ J.erase U, ∀ w ∈ J.erase U, See A v = See A w

theorem arrange (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U p t) : Nonempty (q.Bypass H J U) := by
  obtain ⟨V,hv,W,hw,he,hvp,hwt⟩ := q.bypass_exists hj tree a
  obtain ⟨b,hb⟩ := he.2
  obtain ⟨hb,hm⟩ := mem_inter.mp hb
  refine ⟨b,⟨V,hv,W,hw,he.ne,hb⟩,?_,?_⟩
  · have hcost : c b < d.s (R.level+1) := (mem_filter.mp hm).2
    rw [d.succ,Bands.factor] at hcost
    exact hcost.le
  intro A l hL hh h0 h1
  have connect := fun {X Y} hr => q.rest_agree hL hh h0 (V := X) (W := Y) hr
  have h := (hh _ (mem_erase.mp hv).2).equal (hh _ (mem_erase.mp hw).2) hb h1
  have both := (connect hvp).trans (h.trans (connect hwt).symm)
  have same (v : Piece n) (h' : v ∈ J.erase U) : See A p = See A v :=
    (a.either tree.connect h').elim (fun h => connect h) (fun h => both.trans (connect h))
  exact fun v hv w hw => (same _ hv).symm.trans (same _ hw)

end Reservations.Bands.Region.Schedule
