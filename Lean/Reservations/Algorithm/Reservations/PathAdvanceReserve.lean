import Reservations.PathAdvanceFork
import Reservations.PathBypassKit

/-!
# A reservation at the owner of a pendant leaf

For even earlier incidence the new link connects one branch to the
leaf. Keep the other branch at the owner and offer everything except
the kept branch. For odd earlier incidence connect both branches to
the leaf and offer every neighbour of the owner.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W V Y X Z : Piece n}
  {H T : Labels q.final.card} {l : Label q.final.card → Label n} {G : Edges n}
  {b m r : Label n} {A : Piece n}

structure Fork (q : Schedule R R.children) (T : Labels q.final.card)
    (J : Finset (Piece n)) (U W V Y X Z : Piece n) : Prop where
  center : U ∈ J ∩ q.ordinary
  leaf : W ∈ J
  left : V ∈ J
  right : Y ∈ J
  vu : V ≠ U
  yu : Y ≠ U
  vw : V ≠ W
  yw : Y ≠ W
  first : (q.indexed T).Adj U X
  second : (q.indexed T).Adj U Z
  tip : (q.indexed T).Adj U W
  apart : X ≠ Z
  xw : X ≠ W
  zw : Z ≠ W
  neighbors : q.neighbors U = {X,Z,W}
  near : (remaining (q.indexed T) (J.erase U)).Reachable V X
  far : (remaining (q.indexed T) (J.erase U)).Reachable Y Z

namespace OnTree
variable (tree : q.OnTree T J l)
include tree

theorem new_label (hv : V ∈ J) (hw : W ∈ J) (ne : V ≠ W)
    (hb : b ∈ betweenEdges V W) : Internal J b ∧ ¬b.IsDiag := by
  have sub (L) (h : L ∈ J) := q.final_sub (q.blocks.sub J tree.member h)
  exact ⟨⟨_,hv,_,hw,ne,hb⟩,apart_edge (R.children_disjoint (sub V hv) (sub W hw) ne) hb⟩

theorem avoids_other (hu : U ∈ J) (hv : V ∈ J) (hw : W ∈ J) (vu : V ≠ U)
    (wu : W ≠ U) (hb : b ∈ betweenEdges V W) : b ∉ cutEdges U := by
  have sub (L) (h : L ∈ J) := q.final_sub (q.blocks.sub J tree.member h)
  exact absent (R.children_disjoint (sub U hu) (sub V hv) vu.symm)
    (R.children_disjoint (sub U hu) (sub W hw) wu.symm) hb

theorem reserve_at {D : Finset (Piece n)} (hu : U ∈ J ∩ q.ordinary)
    (sub : D ⊆ q.neighbors U) (hr : r ∈ offers U D) (safe : ¬r.IsDiag)
    (hb : Internal J b ∧ ¬b.IsDiag) (hm : Internal J m ∧ ¬m.IsDiag)
    (odd : Odd (crossings U G + (crossings U {b} + crossings U {m})))
    (flat : ∀ A, Whole A J → (∀ e ∈ q.restEdges T U, l e ∉ cutEdges A) →
      b ∉ cutEdges A → m ∉ cutEdges A →
      ∀ V ∈ D, See A U = See A V → ∀ Z ∈ q.neighbors U, See A U = See A Z) :
    q.BlockKit J G (copies (q.restEdges T U) l + ({b}+{m}),{⟨U,offers U D,r⟩}) := by
  let z : Rule n := ⟨U,offers U D,r⟩
  have entry {e} (he : e ∈ copies (q.restEdges T U) l + ({b}+{m} : Edges n)) :
      Internal J e ∧ ¬e.IsDiag := by
    rcases Multiset.mem_add.mp he with h|h
    · obtain ⟨a,ha,rfl⟩ := mem_copies.mp h
      exact ⟨tree.internal (q.rest_mem.mp ha).1,tree.safe (q.rest_mem.mp ha).1⟩
    rcases Multiset.mem_add.mp h with h|h
    · exact (Multiset.mem_singleton.mp h).symm ▸ hb
    exact (Multiset.mem_singleton.mp h).symm ▸ hm
  refine ⟨⟨fun _ he => (entry he).2,?_⟩,?_,fun _ he => (entry he).1,?_,?_⟩
  · intro a ha
    obtain rfl := Multiset.mem_singleton.mp ha
    exact safe
  · intro a ha
    obtain rfl := Multiset.mem_singleton.mp ha
    change Odd (crossings U (G + (copies (q.restEdges T U) l + ({b}+{m}))))
    rwa [crossed,crossed,crossed,q.rest_quiet tree (mem_inter.mp hu).1,zero_add]
  · intro a ha
    obtain rfl := Multiset.mem_singleton.mp ha
    exact mem_inter.mp hu
  intro A hit whole
  have rest (e) (he : e ∈ q.restEdges T U) : l e ∉ cutEdges A :=
    hit.1 _ (Multiset.mem_add.mpr (.inl (mem_copies.mpr ⟨_,he,rfl⟩)))
  obtain ⟨i,hi,hn⟩ := z.obtains (hit.2 z (Multiset.mem_singleton_self _)) hr
  obtain ⟨V,hv,_,_,eq⟩ := q.see_offer tree.member (mem_inter.mp hu).1 (mem_inter.mp hu).2
    whole D sub hi hn
  have neighbors := flat A whole rest
    (hit.1 _ (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))))))
    (hit.1 _ (Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))))))
    V hv eq
  have all (Y) (hy : Y ∈ J) : See A U = See A Y := by
    by_cases h : Y = U
    · rw [h]
    obtain ⟨X,hx,adj,hr⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨h,hy⟩)
      (tree.connect Y hy U (mem_inter.mp hu).1)
    have mem : X ∈ q.neighbors U := mem_filter.mpr
      ⟨q.blocks.sub _ tree.member (mem_erase.mp hx).2,q.indexed_le tree.sub adj⟩
    exact (neighbors X mem).trans (q.rest_agree tree whole rest hr).symm
  exact fun u hu v hv => (all u hu).symm.trans (all v hv)

end OnTree

namespace Fork
variable (f : q.Fork T J U W V Y X Z) (tree : q.OnTree T J l)
include f tree

theorem even_reserve (par : Even (crossings U G))
    (hb : b ∈ betweenEdges V W) (hm : m ∈ betweenEdges U Z) (hr : r ∈ betweenEdges U W) :
    q.BlockKit J G (copies (q.restEdges T U) l + ({b}+{m}),
      {⟨U,offers U ((q.neighbors U).erase Z),r⟩}) := by
  have hu := (mem_inter.mp f.center).1
  have hz := (q.indexed_local tree.forest.sub f.second).2
  have hw : W ∈ (q.neighbors U).erase Z := mem_erase.mpr ⟨f.zw.symm,by rw [f.neighbors];simp⟩
  refine tree.reserve_at f.center (erase_subset _ _) (mem_offers.mpr ⟨_,hw,hr⟩)
    (tree.new_label hu f.leaf f.tip.ne hr).2 (tree.new_label f.left f.leaf f.vw hb)
    (tree.new_label hu hz f.second.ne hm) ?_ ?_
  · have notb := tree.avoids_other hu f.left f.leaf f.vu f.tip.ne.symm hb
    have mem := incident (R.children_disjoint (q.final_sub (q.blocks.sub _ tree.member hu))
      (q.final_sub (q.blocks.sub _ tree.member hz)) f.second.ne) hm
    simpa [crossings,Multiset.filter_singleton,notb,mem] using par.add_odd odd_one
  intro A whole rest nb nm Q hQ eq S hS
  have h₁ : See A X = See A W := (q.rest_agree tree whole rest f.near).symm.trans
    ((whole _ f.left).equal (whole _ f.leaf) hb nb)
  have h₂ := (whole _ hu).equal (whole _ hz) hm nm
  rw [f.neighbors,mem_erase,mem_insert,mem_insert,mem_singleton] at hQ
  have h₃ : See A U = See A W := by
    rcases hQ.2 with h|h|h
    · exact eq.trans (h.symm ▸ h₁)
    · exact (hQ.1 h).elim
    exact h ▸ eq
  rw [f.neighbors,mem_insert,mem_insert,mem_singleton] at hS
  rcases hS with rfl|rfl|rfl
  · exact h₃.trans h₁.symm
  · exact h₂
  exact h₃

theorem odd_reserve (par : Odd (crossings U G))
    (hb : b ∈ betweenEdges V W) (hm : m ∈ betweenEdges Y W) (hr : r ∈ betweenEdges U W) :
    q.BlockKit J G (copies (q.restEdges T U) l + ({b}+{m}),
      {⟨U,offers U (q.neighbors U),r⟩}) := by
  have hu := (mem_inter.mp f.center).1
  have hw : W ∈ q.neighbors U := by rw [f.neighbors];simp
  refine tree.reserve_at f.center Subset.rfl (mem_offers.mpr ⟨_,hw,hr⟩)
    (tree.new_label hu f.leaf f.tip.ne hr).2 (tree.new_label f.left f.leaf f.vw hb)
    (tree.new_label f.right f.leaf f.yw hm) ?_ ?_
  · have notb := tree.avoids_other hu f.left f.leaf f.vu f.tip.ne.symm hb
    have notm := tree.avoids_other hu f.right f.leaf f.yu f.tip.ne.symm hm
    simpa [crossings,Multiset.filter_singleton,notb,notm] using par
  intro A whole rest nb nm Q hQ eq S hS
  have near : See A X = See A W := (q.rest_agree tree whole rest f.near).symm.trans
    ((whole _ f.left).equal (whole _ f.leaf) hb nb)
  have far : See A Z = See A W := (q.rest_agree tree whole rest f.far).symm.trans
    ((whole _ f.right).equal (whole _ f.leaf) hm nm)
  have side (D) (h : D ∈ q.neighbors U) : See A D = See A W := by
    rw [f.neighbors,mem_insert,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact near
    · exact far
    exact rfl
  exact eq.trans ((side Q hQ).trans (side S hS).symm)

end Fork
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Fork.even_reserve
#print axioms Reservations.Bands.Region.Schedule.Fork.odd_reserve
