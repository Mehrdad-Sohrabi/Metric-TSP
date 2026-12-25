import Reservations.PathSoftMenu

/-! # Physical score and validity, with both soft-chord ends selected -/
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

namespace HardChoice.Release
variable {a : q.HardChoice H J} (r : a.Release)

def score (F : Finset (Piece n)) (l : Label q.final.card → Label n) :=
  ∑ V ∈ a.selected, (c (l (r.take V)) -
    c (r.repair F l V) * (1 - q.prize H J V + (∑ X ∈ F, q.bond q.F V X) +
       ∑ W ∈ a.forbidden V, pairSum x V W))

theorem fees (hc : IsMetric c) (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
    (F : Finset (Piece n)) :
    (∑ V ∈ a.selected, Rule.fee c x (r.rule F l V)) + r.score F l ≤
      ∑ V ∈ a.selected, c (l (r.take V)) := by
  rw [score,← sum_add_distrib]
  refine sum_le_sum fun V hv => ?_
  have h := mul_le_mul_of_nonneg_left (a.omitted F hx tree hv) (hc.nonneg (r.repair F l V))
  change Rule.fee c x (r.rule F l V) ≤ _ at h
  linarith only [h]

def kit (l : Label q.final.card → Label n) : Kit n :=
  (copies r.left l,a.selected.val.map (r.rule ∅ l))

theorem rule_mem {s} : s ∈ (r.kit l).2 ↔ ∃ V ∈ a.selected, r.rule ∅ l V = s := by
  simp only [kit,Multiset.mem_map,mem_val]

theorem valid (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (par : ∀ V ∈ a.selected, Even (crossings V G)) :
    q.BlockKit J G (r.kit l) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_copies.mp hi
    exact tree.safe (r.kept he)
  · intro s hs
    obtain ⟨V,hv,rfl⟩ := r.rule_mem.mp hs
    exact r.safe ∅ tree hv (notMem_empty _)
  · intro s hs
    obtain ⟨V,hv,rfl⟩ := r.rule_mem.mp hs
    change Odd (crossings V (G + copies r.left l))
    rw [crossed,r.crossings_one tree hv]
    exact (par _ hv).add_odd odd_one
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_copies.mp hi
    exact tree.internal (r.kept he)
  · intro s hs
    obtain ⟨V,hv,rfl⟩ := r.rule_mem.mp hs
    exact ⟨a.member hv,a.ordinary _ hv⟩
  intro A hit ha
  refine Soft.connected (mem_filter.mp hj).2 (q.indexed_le tree.sub) tree.connect
    a.system a.free (a.alignment hj tree) ?_ ?_
  · intro i _ j _ edge hi hj
    obtain ⟨e,he,hm⟩ := OnTree.realizes edge
    exact tree.agree ha e he hm (hit.1 _ (mem_copies.mpr ⟨_,r.keep he hm hi hj,rfl⟩))
  intro V hv
  have hh := hit.2 _ (r.rule_mem.mpr ⟨V,hv,rfl⟩)
  obtain ⟨W,hw,he,hn,hm,_,heq⟩ := r.target ∅ tree hv (notMem_empty _) ha hh
  exact ⟨_,hw,he,hn,hm,heq⟩

theorem credit (hc : IsMetric c) (hx : x ∈ subtourLP n) (tree : q.OnTree H J l) :
    Charge c c x (r.kit l) + r.score ∅ l ≤ ∑ e ∈ H, c (l e) := by
  rw [kit,charge_indexed,r.sum_split (fun i => c (l i)),add_assoc]
  exact add_le_add le_rfl (r.fees hc hx tree ∅)

end HardChoice.Release
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HardChoice.Release.valid
#print axioms Reservations.Bands.Region.Schedule.HardChoice.Release.credit
