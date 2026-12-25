import Reservations.PathNextTightLeaf

/-!
# §6.7. The remaining pendant configuration in a two-pole block

All statements describe the actual chosen tree, bonds and LP cuts.
No bound on the number of missed edges or on the completion is used.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

open Paths.Price (z₀ X₀)

def SecondChord (q : Schedule R R.children) (J : Finset (Piece n)) (U W V : Piece n) :=
  V ∈ J ∩ q.ordinary ∧ V ≠ U ∧ W ∈ q.neighbors V ∧
    ∃ Z ∈ q.isolates J, Z ≠ W ∧ Z ∈ q.neighbors V

structure PendingLeaf (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U W : Piece n) : Prop where
  ordinary : U ∈ J ∩ q.ordinary
  terminal : W ∈ q.isolates J
  attached : (q.indexed T).Adj U W
  leaf : Residual.LeafAt (q.indexed T) J W U
  sides : ∀ X, (q.indexed H).Adj U X → X ∈ q.ordinary
  only : ∀ V ∈ q.neighbors U, V ∉ usable R.graph J U → V = W
  large : (z₀:ℝ) < q.bond q.F U W
  upper : ∀ V ∈ J ∩ q.ordinary, q.bond q.F V W < 0.35135
  cut : cutSum x W < 2.13274
  alternatives : ∃ V Y, V ≠ Y ∧ q.SecondChord J U W V ∧ q.SecondChord J U W Y ∧
    (X₀:ℝ) < q.bond q.F V W + q.bond q.F Y W ∧ 0.2659 < q.bond q.F V W + q.bond q.F Y W

theorem MissBatch.Pressed.pending {M : q.MissBatch H T J} (h : M.Pressed U W)
    (hx : x ∈ subtourLP n) (hs : M.short W) : q.PendingLeaf H T J U W := by
  obtain ⟨upper,mass,cut⟩ := h.short_bounds hx hs
  refine ⟨h.regular,h.terminal,h.attached,h.leaf,fun _ => h.ordinary_sides,
    fun _ => h.only_chord,h.large,upper,cut,?_⟩
  obtain ⟨V,Y,ne,he⟩ := card_eq_two.mp h.two
  have hm := h.mass
  rw [MissBatch.externalMass,he,sum_pair ne] at hm mass
  exact ⟨V,Y,ne,h.choices (by rw [he];simp),h.choices (by rw [he];simp),hm,mass⟩

theorem PendingLeaf.completion {B : q.BlockTrees} (p : q.PendingLeaf H T J U W)
    (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) : (z₀:ℝ) < B.completionCap J := by
  have h := capped_stars (B:=B) (I:={W}) hx hj (fun _ => U)
    (fun _ _ => p.ordinary) (singleton_subset_iff.mpr p.terminal)
  rw [sum_singleton] at h
  exact (lt_min MissBatch.cutFacts.2.1 p.large).trans_le h

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

structure PathPending (J : Finset (Piece n)) : Prop where
  three : 3 ≤ (q.isolates J).card
  four : 4 ≤ P.failures J
  inner : 2 ≤ P.innerFailures J
  bridges : 2 ≤ (q.innerBridges J).card
  cap : (z₀:ℝ) < B.completionCap J
  witness : ∃ U W, q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W

theorem pending_path (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J) :
    P.PathPending J := by
  obtain ⟨M⟩ := b.has_batch
  obtain ⟨W,hw,he⟩ := P.short_charge A G M hx hq hs hsat h hm
  obtain ⟨U,g⟩ := M.pressured hx hw (M.short_unmet hx hw he)
  have hh := g.pending hx he
  exact ⟨g.three_isolates,g.missed_four,g.missed_pair,
    g.missed_pair.trans (P.inner_le_bridges A b.g.rel.1),
    hh.completion hx b.g.rel.1,U,W,hh⟩

theorem two_poles_pending (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0)
    (ht : (q.terminals J).card = (q.isolates J).card+2) : P.PathPending J := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have g : q.TwoPoles J := ⟨r.prior.shape.support.shape.focused.rel,ht,by have := r.multiple;omega⟩
  have hb := (mem_filter.mp hj).1
  exact P.pending_path A G hx hq hs hsat h hm
    ⟨g,by rw [g.rank,r.prior.shape.poles g],B.basis J hb,
      q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.two_poles_pending
