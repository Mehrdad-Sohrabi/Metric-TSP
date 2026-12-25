import Reservations.PathNextOrdinaryFlags

/-!
# §6.7. The attached host saves one full failure price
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

namespace TwoLeaves
variable (g : q.TwoLeaves H T J)
include g

variable {B : q.BlockTrees}

theorem cheaper (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (ha : (q.indexed T).Adj U W) (hl : Residual.LeafAt (q.indexed T) J W U)
    (hc : B.completionCap J < 0.148)
    (hpair : usable R.graph J U = {X,Y}) (hne : X ≠ Y) :
    face x U X + face x U Y ≤ q.loss U + q.extra U + (Column.f:ℝ) := by
  have hx' : X ∈ usable R.graph J U := by rw [hpair];simp
  have hy' : Y ∈ usable R.graph J U := by rw [hpair];simp
  have hs := q.extra_le g.rel.1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
  rw [hpair,sum_pair hne] at hs
  by_cases h₁ : 1 ≤ pairSum x U X
  · rw [show face x U X = 0 by rw [face,min_eq_left h₁,sub_self]]
    linarith only [q.raw_deficit hx hq g.rel.1 hu hy',hs,surcharge_nn (x:=x) X]
  by_cases h₂ : 1 ≤ pairSum x U Y
  · rw [show face x U Y = 0 by rw [face,min_eq_left h₂,sub_self]]
    linarith only [q.raw_deficit hx hq g.rel.1 hu hx',hs,surcharge_nn (x:=x) Y]
  have hconf := g.confined hu hw ha hl
  rw [hpair] at hconf
  have hW : W ∉ ({X,Y} : Finset _) := by
    rw [← hpair]
    exact fun h => disjoint_left.mp (mem_filter.mp hw).2
      (usable_symm (mem_inter.mp hu).1 h) (mem_inter.mp hu).2
  have hsum := sum_le_sum_of_subset_of_nonneg hconf (f:=pairSum x U)
    (fun _ _ _ => pairSum_nonneg hx.1 _ _)
  rw [sum_insert hW,sum_pair hne] at hsum
  have hcap := isolate_chord_covered hx g.rel.1 hu hw (hc.trans (by norm_num))
  rw [bond,ite_eq_left (q.indexed_mono (g.tree.sub.trans (q.block_sub J)) ha)] at hcap
  have hh : q.loss U = cutSum x U - ∑ Z ∈ q.neighbors U, pairSum x U Z := rfl
  have hn := R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))
  rw [face,face,min_eq_right (le_of_not_ge h₁),min_eq_right (le_of_not_ge h₂)]
  linarith only [hsum,hcap,hc,hh,hn,q.extra_nn U,show (0.148:ℝ) ≤ Column.f by norm_num [Column.f]]

theorem pair_fee (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ J ∩ q.ordinary) (hw : W ∈ q.isolates J)
    (ha : (q.indexed T).Adj V W) (hl : Residual.LeafAt (q.indexed T) J W V)
    (hc : B.completionCap J < 0.148) :
    (∑ e ∈ q.linksAt H U, (1-q.cap e)) + (if U = V then (Column.f:ℝ) else 0) ≤
      2*q.loss U + q.extra U + (Column.f:ℝ)*2 := by
  obtain ⟨e,f,ne,eq⟩ := card_eq_two.mp (g.ordinary_two hu)
  have he : e ∈ q.linksAt H U := by rw [eq];simp
  have hf : f ∈ q.linksAt H U := by rw [eq];simp
  obtain ⟨X,_,e₁,e₂⟩ := q.linksAt_other (g.hh.1.sub.trans inter_subset_right) he
  obtain ⟨Y,_,f₁,f₂⟩ := q.linksAt_other (g.hh.1.sub.trans inter_subset_right) hf
  have hne : X ≠ Y := fun h => ne (Sym2.map.injective q.U_inj (by rw [e₂,f₂,h]))
  have hx' := q.basis_core g.rel.1 g.hh.1 e₁
  have hy' := q.basis_core g.rel.1 g.hh.1 f₁
  have pair : usable R.graph J U = {X,Y} := by
    refine (eq_of_subset_of_card_le (insert_subset hx' (singleton_subset_iff.mpr hy')) ?_).symm
    rw [(g.full hu).2.1,card_pair hne]
  rw [eq,sum_pair ne,cap,cap,q.oriented_mass e₂,q.oriented_mass f₂,← face,← face]
  split
  next h =>
    subst V
    linarith only [g.cheaper hx hq hu hw ha hl hc pair hne,
      q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)]
  have hs := q.extra_le g.rel.1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
  rw [pair,sum_pair hne] at hs
  linarith only [hs,q.raw_deficit hx hq g.rel.1 hu hx',q.raw_deficit hx hq g.rel.1 hu hy']

end TwoLeaves
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoLeaves.pair_fee
