import Reservations.PathTwoEdges

/-!
# Section 6.3, intact witnesses outside a single bypass

A center edit changes incidence only at the center, its two neighbors,
and the two bypass ends. At every other full witness both original
links are still present, as is the even parity required for releasing
the successor.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  {H : Labels q.final.card} {U V W Y Z X : Piece n} {e b : Label q.final.card}
  {l : Label q.final.card → Label n}

theorem OnTree.avoids (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U V W)
    (h : Y ≠ U) (hv : Y ≠ V) (hw : Y ≠ W)
    (he : e ∈ H) (hy : Y ∈ Sym2.map q.U e) : U ∉ Sym2.map q.U e := by
  obtain ⟨C,hc,D,hd,hcd,eq,_⟩ := tree.occurrence he
  rw [eq,Sym2.mem_iff] at hy ⊢
  rintro (rfl|rfl)
  · have hh := hy.resolve_left h
    exact (a.limited _ hd hcd).elim (fun t => hv (hh.trans t)) (fun t => hw (hh.trans t))
  have hh := hy.resolve_right h
  exact (a.limited _ hc hcd.symm).elim (fun t => hv (hh.trans t)) (fun t => hw (hh.trans t))

theorem OnTree.rest_count (tree : q.OnTree H J l)
    (a : Interior R.graph (q.indexed H) J U V W) (hy : Y ∈ J)
    (h : Y ≠ U) (hv : Y ≠ V) (hw : Y ≠ W) :
    crossings Y (copies (q.restEdges H U) l) = crossings Y (copies H l) := by
  have heq : (q.restEdges H U).filter (fun e => l e ∈ cutEdges Y) =
      H.filter (fun e => l e ∈ cutEdges Y) := by
    ext i
    rw [mem_filter,mem_filter,q.rest_mem]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h' => ⟨⟨h'.1,?_⟩,h'.2⟩⟩
    exact tree.avoids a h hv hw h'.1 ((tree.touches h'.1
      (q.final_sub (q.blocks.sub _ tree.member hy))).mp h'.2)
  unfold crossings copies
  rw [Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map]
  exact congrArg Finset.card heq

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def Preserves (J : Finset (Piece n)) (D : P.Decision A G J)
    (mask : Finset (Piece n)) : Prop :=
  ∀ Y ∈ J, Y ∉ mask → Y ∈ q.ordinary → Even (crossings Y G) →
    ∀ Z X, Interior R.graph (q.indexed (q.portion P.tree J)) J Y Z X →
    ∃ e, D.May Y X e

theorem unedited_preserves (hj : J ∈ q.cyclic) (hn : ¬(J ∩ A.edits G).Nonempty) :
    P.Preserves A G J (P.uneditedChoice A G (mem_filter.mp hj).1 hn Subset.rfl
      ((P.atTree (mem_filter.mp hj).1).plain G) rfl) ∅ := by
  intro Y hy _ ho he Z X b
  let tree := P.atTree (mem_filter.mp hj).1
  obtain ⟨e,he',eq⟩ := OnTree.realizes (b.matched tree.connect)
  refine ⟨e,mem_inter.mpr ⟨hy,ho⟩,(mem_erase.mp b.right.1).2,
    mem_sdiff.mpr ⟨he',P.successor_charged hj ho b he' eq⟩,eq,?_,?_⟩
  · change Even (crossings Y (G+copies (q.portion P.tree J) P.labels))
    rw [Route.crossed,tree.pair b]
    exact he.add even_two
  intro r hr
  exact (Multiset.notMem_zero _ hr).elim

theorem bypass_preserves (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U V W)
    (z : q.Jump (q.portion P.tree J) J U)
    (valid : q.BlockKit J G (z.toBypass.kit P.labels e)) :
    ∃ mask : Finset (Piece n), mask.card ≤ 4 ∧
      P.Preserves A G J (P.bypassChoice A G (mem_filter.mp hj).1 hu z valid) mask := by
  obtain ⟨C,hc,D,hd,_,hl⟩ := z.place
  refine ⟨{V,W,C,D},?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  intro Y hy hm ho he Z X b
  simp only [mem_insert,mem_singleton,not_or] at hm
  obtain ⟨hv,hw,hc',hd'⟩ := hm
  have hi : Y ≠ U := by
    intro ht
    exact (A.blocked_info G (A.edits_sub G (mem_inter.mp hu).2)).2 (ht ▸ he)
  have hj' := (mem_filter.mp hj).1
  let tree := P.atTree hj'
  obtain ⟨i,hi',eq⟩ := OnTree.realizes (b.matched tree.connect)
  have hn := tree.avoids a hi hv hw hi' (show Y ∈ Sym2.map q.U i from by rw [eq];simp)
  refine ⟨i,mem_inter.mpr ⟨hy,ho⟩,(mem_erase.mp b.right.1).2,
    mem_sdiff.mpr ⟨q.rest_mem.mpr ⟨hi',hn⟩,P.successor_charged hj ho b hi' eq⟩,eq,?_,?_⟩
  · have hsub (K) (hk : K ∈ J) := q.final_sub (q.blocks.sub _ hj' hk)
    have hz : z.link ∉ cutEdges Y :=
      absent (R.children_disjoint (hsub _ hy) (hsub _ (mem_erase.mp hc).2) hc')
        (R.children_disjoint (hsub _ hy) (hsub _ (mem_erase.mp hd).2) hd') hl
    change Even (crossings Y (G+(copies (q.restEdges (q.portion P.tree J) U) P.labels + {z.link})))
    rw [Route.crossed,Route.crossed,Route.quiet (G:={z.link}) (by simpa using hz),
      add_zero,tree.rest_count a hy hi hv hw,tree.pair b]
    exact he.add even_two
  intro r hr
  obtain rfl := Multiset.mem_singleton.mp hr
  exact mt (tree.touches hi' (q.final_sub (q.blocks.sub _ hj' a.inside))).mp hn

end PriceRun
end Reservations.Bands.Region.Schedule
