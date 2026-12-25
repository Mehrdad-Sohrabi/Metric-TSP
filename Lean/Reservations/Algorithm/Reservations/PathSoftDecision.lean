import Reservations.PathSoftEditedValid
import Reservations.PathSparseOffer

/-! # Section 6.3, physical soft choices including unspent successor tracking -/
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

def softChoice (hj : J ∈ q.blocks.blocks) (yes : U ∈ J ∩ A.edits G)
    {p t : Piece n} {y : q.EditJump (q.portion P.tree J) J U} (D : SoftEdit y G p t)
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

namespace Decision
variable {P A G} (D : P.Decision A G J)

def earned :=
  P.credit J D.kit + (∑ i ∈ q.portion P.tree J, P.surchargeAt i) -
    cost (fun b => R.price*S.tracking b) (copies D.pay P.labels)

theorem covers : P.credit J D.kit ≤ D.earned := by
  rw [earned]
  linarith only [P.retained D.charged]

theorem successor {b : q.HardChoice (q.portion P.tree J) J}
    (r : b.Release) (hk : D.pay ⊆ r.left) :
    P.credit J D.kit + (∑ V ∈ b.selected, P.surchargeAt (r.take V)) ≤ D.earned := by
  have hs : cost (fun b => R.price*S.tracking b) (copies D.pay P.labels) ≤
      ∑ i ∈ r.left, P.surchargeAt i := by
    rw [cost_copies]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hk fun _ _ _ => P.surchargeAt_nn _)
    refine sum_le_sum fun i hi => ?_
    have hm := mem_sdiff.mp (D.charged hi)
    exact (P.surchargeAt_eq (mem_inter.mp hm.1).1 hm.2).ge
  rw [earned,r.sum_split P.surchargeAt]
  linarith only [hs]

end Decision

def softScore {b : q.HardChoice (q.portion P.tree J) J}
    (r : b.Release) (F : Finset (Piece n)) :=
  r.score F P.labels + ∑ V ∈ b.selected, P.surchargeAt (r.take V)

theorem soft_regular (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty)
    {b : q.HardChoice (q.portion P.tree J) J} (r : b.Release)
    (par : ∀ V ∈ b.selected, Even (crossings V G)) :
    ∃ D : P.Decision A G J, P.softScore r ∅ ≤ D.earned := by
  have hb := (mem_filter.mp hj).1
  let D := P.uneditedChoice A G hb hn r.kept (r.valid hj (P.atTree hb) par) rfl
  refine ⟨D,le_trans ?_ (D.successor r sdiff_subset)⟩
  exact add_le_add (le_sub_iff_add_le'.mpr (r.credit hc hx (P.atTree hb))) le_rfl

theorem soft_edited (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    {y : q.EditJump (q.portion P.tree J) J U} (m : SoftEdit y G p t) :
    ∃ D : P.Decision A G J, D.ends ≤ y.oddEnds G ∧
      R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore m.r {U} ≤ D.earned := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G hb hu
  obtain ⟨b,hb',eb⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨e,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
  let D := P.softChoice A G hb hu m (m.valid hx hj tree a ho odd he ea)
  refine ⟨D,D.edited hb y ?_,?_⟩
  · intro i hi hn
    exact ite_eq_left ((mem_insert.mp hi).resolve_right (fun hh => hn (mem_inter.mp hh).2))
  have hk : D.pay ⊆ m.r.left :=
    fun _ h => (q.rest_mem.mp (mem_sdiff.mp h).1).1
  have hg : R.price*(1-(Column.theta:ℝ)-Column.rho) + m.r.score {U} P.labels ≤
      P.credit J D.kit := by
    refine le_sub_iff_add_le'.mpr ?_
    rw [← add_assoc]
    exact m.credit hc hx tree a ho odd he hb' ea eb
  rw [softScore,← add_assoc]
  exact le_trans (add_le_add hg le_rfl) (D.successor m.r hk)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_regular
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_edited
