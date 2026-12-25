import Reservations.PathSoftOffer

/-! # The clear half is already included in the sparse packing value

A clear positive witness has exactly its two tree neighbors in the
regional graph. Thus either forest color is sparse among clear cells.
Outside the four edited positions the center cannot remove any weight. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 1820000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J F : Finset (Piece n)} {U V W p t : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  {G : Edges n}

theorem clear_link (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (pos : 0 < q.clearPart (q.portion P.tree J) J G F V)
    (hu : U ∈ J) (adj : R.graph.Adj V U) : (q.indexed (q.portion P.tree J)).Adj V U := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  rw [clearPart] at pos
  split at pos
  next h =>
    rw [eligibleAt] at pos
    split at pos
    · obtain ⟨a,ha,_⟩ := q.positive_prize hx hb pos
      obtain ⟨_,_,b,z,_⟩ := q.options_mem.mp ha
      have eq : {a,b} = q.neighbors V := by
        have sub := q.usable_neighbors (q.blocks.sub _ hb) V
        rw [z.full] at sub
        exact eq_of_subset_of_card_le sub ((card_pair z.different).symm ▸ h.2)
      have mem : U ∈ q.neighbors V :=
        mem_filter.mpr ⟨q.blocks.sub _ hb hu,adj⟩
      rw [←eq,mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl
      · exact z.flip.matched tree.connect
      exact z.matched tree.connect
    exact (lt_irrefl _ pos).elim
  exact (lt_irrefl _ pos).elim

theorem clear_half (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (G : Edges n)
    (F : Finset (Piece n)) (w : Piece n → ℝ)
    (same : ∀ V ∈ J, 0 < q.clearPart (q.portion P.tree J) J G F V →
      q.clearPart (q.portion P.tree J) J G F V = w V) :
    (∑ V ∈ J, q.clearPart (q.portion P.tree J) J G F V)/2 ≤ Packing.best R J w := by
  let g := q.clearPart (q.portion P.tree J) J G F
  let W := J.filter fun V => 0 < g V
  obtain ⟨D,sub,free,half⟩ := P.half_color W g
  have eq : (∑ V ∈ W, g V) = ∑ V ∈ J, g V := by
    refine sum_subset (filter_subset _ _) (fun V hV out => ?_)
    exact le_antisymm (le_of_not_gt (fun h => out (mem_filter.mpr ⟨hV,h⟩))) (q.clear_nn ..)
  have valid (V) (hv : V ∈ D) : V ∈ J ∧ 0 < g V := mem_filter.mp (sub hv)
  have exact' (V) (hv : V ∈ D) : g V = w V := same V (valid _ hv).1 (valid _ hv).2
  rw [eq,show (∑ V ∈ D, g V) = (∑ V ∈ D, w V) from sum_congr rfl exact'] at half
  refine half.trans (Packing.dominates R w (fun V hv => (valid V hv).1) ?_ ?_)
  · intro V hV U hU adj
    exact free _ hV _ hU (q.indexed_mono inter_subset_left
      (P.clear_link hx hj (valid _ hV).2 (valid _ hU).1 adj))
  intro V hV
  rw [← exact' V hV]
  exact (valid V hV).2

theorem clear_gain (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U) (G : Edges n)
    (V : Piece n) (hv : V ∈ J)
    (pos : 0 < q.clearPart (q.portion P.tree J) J G (y.mask p t) V) :
    q.clearPart (q.portion P.tree J) J G (y.mask p t) V = y.gain G p t V := by
  have h : V ∉ y.mask p t ∧ (q.neighbors V).card ≤ 2 := by
    by_contra h
    simp [clearPart,h] at pos
  have off : ¬ (q.indexed q.F).Adj U V := by
    intro adj
    have link := P.clear_link hx hj pos a.inside (q.indexed_le Subset.rfl adj.symm)
    rcases a.limited _ hv link.symm with rfl|rfl <;>
      exact h.1 (by simp [EditJump.mask])
  rw [clearPart,ite_eq_left h,EditJump.gain,ite_eq_right h.1,trim,bond,ite_eq_right off,
    sub_zero,max_eq_right (q.eligibleAt_nn ..)]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.clear_half
#print axioms Reservations.Bands.Region.Schedule.PriceRun.clear_gain
