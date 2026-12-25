import Reservations.PathMixedPrice
import Reservations.PathImprovedDecision

/-! # Choosing a mixed release without violating the stopped-forest invariant -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def mixedChoice (hj : J ∈ q.blocks.blocks) (yes : U ∈ J ∩ A.edits G)
    {p t : Piece n} {y : q.EditJump (q.portion P.tree J) J U} (D : Mixed y G p t)
    {e : Label q.final.card} (hv : q.BlockKit J G (D.kit P.labels e)) :
    P.Decision A G J where
  kit := D.kit P.labels e
  pay := D.left \ P.stopped
  free := insert y.jump.idx (D.left ∩ P.stopped)
  index := fun i => if i = y.jump.idx then y.jump.link else P.labels i
  valid := hv
  split := by
    let F := D.left
    let l := fun i => if i = y.jump.idx then y.jump.link else P.labels i
    have hf : y.jump.idx ∉ F := fun h => y.jump.fresh (P.atTree hj).sub (D.held h)
    have h' : copies (insert y.jump.idx (F ∩ P.stopped)) l = copies (F ∩ P.stopped) P.labels + {y.jump.link} := by
      rw [copies_as_sum,sum_insert (show y.jump.idx ∉ F ∩ P.stopped from
        fun h => hf (mem_inter.mp h).1),copies_as_sum,add_comm]
      refine congrArg₂ (·+·) (sum_congr rfl fun i hi => ?_) ?_
      · rw [show l i = P.labels i from ite_eq_right (fun he : i = y.jump.idx => hf (he ▸ (mem_inter.mp hi).1))]
      rw [show l y.jump.idx = y.jump.link from ite_eq_left rfl]
    change copies F P.labels + {y.jump.link} = copies (F \ P.stopped) P.labels + _
    rw [h',← add_assoc,split_copies]
  charged := sdiff_subset_sdiff (D.held.trans (filter_subset _ _)) Subset.rfl
  sub := insert_subset y.jump.block (inter_subset_left.trans (D.held.trans ((filter_subset _ _).trans inter_subset_right)))
  forest := y.jump.acyclic (inter_subset_left.trans D.held) (P.atTree hj).forest.acyclic
  belongs := by
    intro i hi
    split
    next he => exact he.symm ▸ y.jump.used
    next he =>
      exact (P.atTree hj).label _ (q.rest_mem.mp (D.held (mem_inter.mp
        ((mem_insert.mp hi).resolve_left he)).1)).1
  active := fun _ => insert_nonempty _ _
  change := fun _ => ⟨U,yes⟩
  single := card_le_one.mpr fun i hi j hj => by
    have h (b) (hb : b ∈ insert y.jump.idx (D.left ∩ P.stopped) \
        P.stopped) : b = y.jump.idx := (mem_insert.mp (mem_sdiff.mp hb).1).resolve_right
      (fun hm => (mem_sdiff.mp hb).2 (mem_inter.mp hm).2)
    exact (h i hi).trans (h j hj).symm

theorem run_mixed (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U) :
    ∃ D : P.Decision A G J, R.price*(1-(Column.theta:ℝ)-Column.rho +
      (∑ V ∈ J, y.gain G p t V)/3) ≤ P.credit J D.kit := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G hb hu
  obtain ⟨D⟩ := y.choose_mixed hx hj tree G p t
  obtain ⟨b,hb',eb⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨e,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
  refine ⟨P.mixedChoice A G hb hu D (D.valid hx hj tree a ho odd he ea),?_⟩
  exact le_sub_iff_add_le'.mpr (D.credit hx tree a ho odd he hb' ea eb)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.run_mixed
