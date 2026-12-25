import Reservations.PathAdvanceTurnMarks

/-!
# Direct neighbors away from all ordinary contacts

A terminal touching the ordinary path separates its poles after
the ordinary vertices have been removed. Two such separators cannot
both be reached first. Near a marked pole we can therefore find a
free isolate, then a second one if the first is marked.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def poleSide (q : Schedule R R.children) (J : Finset (Piece n)) (W P : Piece n) :=
  (q.isolates J).filter fun Y => q.noOrdinaryTouch J Y ∧
    (remaining R.graph ((q.terminals J).erase W)).Reachable P Y

theorem noOrdinaryTouch.ne (h : q.noOrdinaryTouch J Y)
    (hw : ¬q.noOrdinaryTouch J W) : Y ≠ W := fun e => hw (e ▸ h)

theorem pole_step (hp : P ∈ q.terminals J) (hy : Y ∈ q.terminals J)
    (pw : P ≠ W) (yw : Y ≠ W) (edge : R.graph.Adj P Y) :
    (remaining R.graph ((q.terminals J).erase W)).Reachable P Y :=
  Adj.reachable (show (remaining R.graph ((q.terminals J).erase W)).Adj P Y from
    ⟨edge,mem_erase.mpr ⟨pw,hp⟩,mem_erase.mpr ⟨yw,hy⟩⟩)

namespace Straight
variable (b : q.Straight H T J)
include b

theorem touch_separates (hp : P ∈ q.twoTerminals J) (hl : L ∈ q.twoTerminals J)
    (pl : P ≠ L) (wi : W ∈ q.isolates J) (hw : ¬q.noOrdinaryTouch J W) :
    ¬ (remaining R.graph ((q.terminals J).erase W)).Reachable P L := by
  unfold noOrdinaryTouch at hw
  push Not at hw
  obtain ⟨U,hu,uw⟩ := hw
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  have uk : U ∈ J \ q.isolates J := mem_sdiff.mpr
    ⟨uj,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 uo⟩
  have sep := b.only_pair.chord_split uk uo (q.terminal_sub J (mem_filter.mp wi).1)
    (fun h => (mem_sdiff.mp h).2 wi) uw (inside_pair hp) (inside_pair hl) pl
  have sub : (q.terminals J).erase W ⊆ (J.erase U).erase W :=
    erase_subset_erase _ (fun V h => mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp h).2 (eq.symm ▸ uo),(mem_sdiff.mp h).1⟩)
  exact fun h => sep (h.mono (remaining_mono _ sub))

theorem sides_disjoint (hp : P ∈ q.twoTerminals J) (hl : L ∈ q.twoTerminals J)
    (pl : P ≠ L) (wi : W ∈ q.isolates J) (hw : ¬q.noOrdinaryTouch J W) :
    Disjoint (q.poleSide J W P) (q.poleSide J W L) := by
  refine disjoint_left.mpr fun _ hy hy' => b.touch_separates hp hl pl wi hw ?_
  exact (mem_filter.mp hy).2.2.trans (mem_filter.mp hy').2.2.symm

theorem two_exits (hp : P ∈ q.twoTerminals J) (xi : X ∈ q.isolates J)
    (yi : Y ∈ q.isolates J)
    (rx : (remaining R.graph ((q.terminals J).erase Y)).Reachable P X)
    (ry : (remaining R.graph ((q.terminals J).erase X)).Reachable P Y) :
    q.noOrdinaryTouch J X ∨ q.noOrdinaryTouch J Y := by
  obtain ⟨L,hl,lp⟩ := b.g.another hp
  have way : (remaining R.graph (q.terminals J)).Reachable P L :=
    ((b.g.via_erase xi hp hl lp).symm.mono (remaining_mono _ (erase_subset _ _))).trans
      ((b.g.via_erase xi hl hp lp.symm).mono (remaining_mono _ (erase_subset _ _)))
  let route (Z V : Piece n) := (remaining R.graph ((q.terminals J).erase Z)).Reachable P V
  have through : route X L ∨ route Y L := by
    refine propagate_reachable way (fun V => route X V ∨ route Y V) (.inl (.refl _)) ?_
    intro U V ih adj
    by_cases vx : V = X
    · exact .inr (vx.symm ▸ rx)
    by_cases vy : V = Y
    · exact .inl (vy.symm ▸ ry)
    have grow {Z} (zi : Z ∈ q.isolates J) (vz : V ≠ Z) (r : route Z U) : route Z V := by
      have ne : U ≠ Z := by
        intro e
        subst U
        have ini : P ∈ (q.terminals J).erase Z := mem_erase.mpr
          ⟨fun eq => (mem_sdiff.mp hp).2 (eq.symm ▸ zi),mem_twoTerminals hp⟩
        have last : Z ∈ (q.terminals J).erase Z :=
          propagate_reachable r (fun D => D ∈ (q.terminals J).erase Z) ini
            (fun _ _ _ edge => edge.2.2)
        exact (mem_erase.mp last).1 rfl
      exact r.trans (pole_step adj.2.1 adj.2.2 ne vz adj.1)
    exact ih.imp (grow xi vx) (grow yi vy)
  rcases through with r|r
  · exact .inl (by_contra fun h => b.touch_separates hp hl lp.symm xi h r)
  exact .inr (by_contra fun h => b.touch_separates hp hl lp.symm yi h r)

theorem first_free (hp : P ∈ q.twoTerminals J) (pm : P ∈ q.marked J)
    (wi : W ∈ q.isolates J) (hw : ¬q.noOrdinaryTouch J W) :
    ∃ Y ∈ q.poleSide J W P, Y ∈ usable R.graph J P := by
  obtain ⟨X,hx,Y,hy,xy⟩ := one_lt_card.mp (b.pole_direct_count hp pm)
  have px {V} (vi : V ∈ q.isolates J) : P ≠ V :=
    fun e => (mem_sdiff.mp hp).2 (e.symm ▸ vi)
  have route {V Z} (hv : V ∈ q.directList J P) (zi : Z ∈ q.isolates J) (ne : V ≠ Z) :=
    pole_step (mem_twoTerminals hp) (mem_inter.mp hv).2 (px zi) ne
      (mem_usable.mp (mem_inter.mp hv).1).2.1
  have xi := b.direct_isolate hp hx
  have yi := b.direct_isolate hp hy
  rcases b.two_exits hp xi yi (route hx yi xy) (route hy xi xy.symm) with h|h
  · exact ⟨X,mem_filter.mpr ⟨xi,h,route hx wi (h.ne hw)⟩,(mem_inter.mp hx).1⟩
  exact ⟨Y,mem_filter.mpr ⟨yi,h,route hy wi (h.ne hw)⟩,(mem_inter.mp hy).1⟩

theorem next_free (hp : P ∈ q.twoTerminals J) (wi : W ∈ q.isolates J)
    (hw : ¬q.noOrdinaryTouch J W) (hy : Y ∈ q.poleSide J W P)
    (py : Y ∈ usable R.graph J P) (ym : Y ∈ q.marked J) :
    ∃ Z ∈ q.poleSide J W P, Z ∈ usable R.graph J Y := by
  obtain ⟨yi,free,reach⟩ := mem_filter.mp hy
  have pt := mem_twoTerminals hp
  have yt := (mem_filter.mp yi).1
  have yp := usable_symm (mem_sdiff.mp pt).1 py
  let S := (usable R.graph J Y).erase P
  have size : 1 < S.card := by
    unfold S
    rw [card_erase_of_mem yp,(mem_filter.mp ym).2.2.2.1]
    decide
  obtain ⟨X,hx,Z,hz,xz⟩ := one_lt_card.mp size
  have term {V} (hv : V ∈ S) : V ∈ q.terminals J := mem_sdiff.mpr
    ⟨(mem_usable.mp (mem_erase.mp hv).2).1,disjoint_left.mp (mem_filter.mp yi).2 (mem_erase.mp hv).2⟩
  have route {V D} (hv : V ∈ S) (di : D ∈ q.isolates J)
      (yd : Y ≠ D) (vd : V ≠ D) :=
    (pole_step pt yt (fun e => (mem_sdiff.mp hp).2 (e.symm ▸ di)) yd
      (mem_usable.mp py).2.1).trans
      (pole_step yt (term hv) yd vd (mem_usable.mp (mem_erase.mp hv).2).2.1)
  have iso {V} (hv : V ∈ S) : V ∈ q.isolates J := by
    by_contra no
    have vp : V ∈ q.twoTerminals J := mem_sdiff.mpr ⟨term hv,no⟩
    exact b.touch_separates hp vp (mem_erase.mp hv).1.symm wi hw
      (route hv wi (free.ne hw) (fun eq => no (eq.symm ▸ wi)))
  have xi := iso hx
  have zi := iso hz
  have choice : q.noOrdinaryTouch J X ∨ q.noOrdinaryTouch J Z := by
    by_cases ax : q.noOrdinaryTouch J X
    · exact .inl ax
    by_cases az : q.noOrdinaryTouch J Z
    · exact .inr az
    exact b.two_exits hp xi zi (route hx zi (free.ne az) xz) (route hz xi (free.ne ax) xz.symm)
  rcases choice with h|h
  · exact ⟨X,mem_filter.mpr ⟨xi,h,route hx wi (free.ne hw) (h.ne hw)⟩,(mem_erase.mp hx).2⟩
  exact ⟨Z,mem_filter.mpr ⟨zi,h,route hz wi (free.ne hw) (h.ne hw)⟩,(mem_erase.mp hz).2⟩

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.next_free
