import Reservations.PathTwoColors
import Reservations.PathExtraRelease

/-!
# Section 6.3, selecting and restoring an independent family of releases

After releasing a successor, each nonadjacent surviving witness keeps
its prior parity. A valid test can therefore be added at every vertex
of a hard-independent subset, with the sum of their actual credits.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun.Decision
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Route
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
  {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
  {U V W Y : Piece n} {e b : Label q.final.card}
  {D : P.Decision A G J}

namespace May

theorem misses (h : D.May U V e) (hj : J ∈ q.blocks.blocks)
    (hw : W ∈ J) (hne : U ≠ W) (hn : ¬(q.indexed P.tree).Adj U W) :
    P.labels e ∉ cutEdges W := by
  have hs (Z) (hz : Z ∈ J) := q.final_sub (q.blocks.sub J hj hz)
  have hv : W ≠ V := fun he => hn (he.symm ▸ h.adjacent)
  exact absent (R.children_disjoint (hs _ hw) (hs _ (mem_inter.mp h.here).1) hne.symm)
    (R.children_disjoint (hs _ hw) (hs _ h.there) hv) (h.local_label hj)

theorem persists (h : D.May U V e) (hj : J ∈ q.blocks.blocks)
    (h' : D.May W Y b) (hne : U ≠ W) (hn : ¬(q.indexed P.tree).Adj U W) :
    (reserve hj h).May W Y b := by
  have hn' : ¬ (q.indexed P.tree).Adj W U := fun ha => hn ha.symm
  have h₁ := h.misses hj (mem_inter.mp h'.here).1 hne hn
  have h₂ := h'.misses hj (mem_inter.mp h.here).1 hne.symm hn'
  have ne : b ≠ e := by
    intro he
    have eq : s(U,V) = s(W,Y) := h.ends.symm.trans ((congrArg (Sym2.map q.U) he.symm).trans h'.ends)
    rcases Sym2.eq_iff.mp eq with hm|hm
    · exact hne hm.1
    exact hn (hm.2 ▸ h.adjacent)
  refine ⟨h'.here,h'.there,mem_erase.mpr ⟨ne,h'.charged⟩,h'.ends,?_,?_⟩
  · change Even (crossings W (G + left D e))
    rw [← h.previous h₁]
    exact h'.parity
  intro r hr
  rcases Multiset.mem_cons.mp hr with rfl|hr
  · exact h₂
  exact h'.silent _ hr

end May

theorem release_all (D : P.Decision A G J) (hj : J ∈ q.blocks.blocks)
    (F : Finset (Piece n)) (w : Piece n → ℝ)
    (sep : ∀ U ∈ F, ∀ V ∈ F, ¬(q.indexed P.tree).Adj U V)
    (h : ∀ U ∈ F, ∃ V e, D.May U V e ∧ w U ≤ P.releaseValue U V e) :
    ∃ D' : P.Decision A G J, P.credit J D.kit + (∑ U ∈ F, w U) ≤ P.credit J D'.kit := by
  induction F using Finset.induction_on generalizing D with
  | empty => exact ⟨D,by simp⟩
  | @insert U F hU ih =>
    obtain ⟨V,e,he,hw⟩ := h U (mem_insert_self _ _)
    have hf : F ⊆ insert U F := subset_insert _ _
    have remain (W) (hW : W ∈ F) :
        ∃ Y b, (May.reserve hj he).May W Y b ∧ w W ≤ P.releaseValue W Y b := by
      obtain ⟨Y,b,hb,hv⟩ := h W (hf hW)
      exact ⟨Y,b,he.persists hj hb (fun eq => hU (eq.symm ▸ hW))
        (sep _ (mem_insert_self _ _) _ (hf hW)),hv⟩
    obtain ⟨D',hd⟩ := ih (May.reserve hj he)
      (fun i hi j hj => sep _ (hf hi) _ (hf hj)) remain
    rw [he.credit hj] at hd
    rw [sum_insert hU]
    exact ⟨D',by linarith only [hd,hw]⟩

theorem release_half (D : P.Decision A G J) (hj : J ∈ q.blocks.blocks)
    (F : Finset (Piece n)) (w : Piece n → ℝ)
    (h : ∀ U ∈ F, ∃ V e, D.May U V e ∧ w U ≤ P.releaseValue U V e) :
    ∃ D' : P.Decision A G J, P.credit J D.kit + (∑ U ∈ F, w U)/2 ≤ P.credit J D'.kit := by
  obtain ⟨V,hV,ha,hb⟩ := P.half_color F w
  obtain ⟨D',hd⟩ := D.release_all hj V w ha (fun U hu => h U (hV hu))
  exact ⟨D',(add_le_add le_rfl hb).trans hd⟩

end Reservations.Bands.Region.Schedule.PriceRun.Decision
#print axioms Reservations.Bands.Region.Schedule.PriceRun.Decision.release_half
