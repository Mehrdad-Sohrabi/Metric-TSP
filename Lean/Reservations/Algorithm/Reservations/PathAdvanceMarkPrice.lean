import Reservations.PathAdvanceStar
import Reservations.PathAdvanceDirect

/-!
# The surplus of one or two marks on a single path

The two edges at a tallest mark pay two copies of the fixed intercept.
Even after charging a second mark at that same height, at least 0.400
remains in addition to the marks.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure Paths.Direct
set_option maxHeartbeats 4800000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {B : q.BlockTrees} {S : q.PriceSeed}


theorem Straight.direct_pair_price (b : q.Straight (B.heavy J) T J)
    (hx : x ∈ subtourLP n) (hq : q.Full) {U} (hu : U ∈ q.marked J) :
    2*(0.832*q.height J U + (Paths.Price.cap:ℝ)) ≤ B.completionCap J + q.directBudget J := by
  have hj := b.g.rel.1
  obtain ⟨V,hv,W,hw,diff,vi,other⟩ := b.direct_pair hu
  have cap := direct_pair_cover (B:=B) hx hj (mem_filter.mp hu).1 hv hw diff vi other
  have nn {Z} (hz : Z ∈ q.marked J) {Y} (hy : Y ∈ usable R.graph J Z) :
      0 ≤ markedExtra x Z Y := q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hz hy)).1
  have sub : {V,W} ⊆ usable R.graph J U := insert_subset hv (singleton_subset_iff.mpr hw)
  have pay : markedExtra x U V + markedExtra x U W ≤ q.directBudget J := by
    rw [← sum_pair (f := fun Y => markedExtra x U Y) diff]
    refine (sum_le_sum_of_subset_of_nonneg sub fun _ h _ => nn hu h).trans ?_
    exact single_le_sum (f:=fun Z => ∑ Y ∈ usable R.graph J Z, markedExtra x Z Y)
      (fun _ h => sum_nonneg fun _ hy => nn h hy) hu
  have he := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hu).1))
  have pv := q.direct_price hx hq hj hu hv
  have pw := q.direct_price hx hq hj hu hw
  rw [Paths.Graphic.charge] at pv pw
  linarith only [cap,pay,he,pv,pw,le_max_left (0:ℝ)
    ((second:ℝ) * q.height J U - (Paths.Price.cap:ℝ))]

theorem markSum_height (hx : x ∈ subtourLP n) (hq : q.Full) (g : q.TwoPoles J) :
    q.allMarks J ≤ 1.25 * ∑ U ∈ q.marked J, q.height J U := by
  rw [allMarks,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [markValue,height,ite_eq_left hp,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine le_add_of_nonneg_right ?_
  split
  · exact mul_nonneg (by norm_num [Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,
      Column.f,Column.zeta,Column.mu,Column.rho,Column.v]) (q.mark_delta hx hq g.rel.1 hp).le
  exact le_rfl

theorem Straight.mark_surplus (b : q.Straight (B.heavy J) T J)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hm : (q.marked J).Nonempty) :
    let m := (q.marked J).card
    (m ≤ 2 → q.allMarks J + 0.400 ≤ B.completionCap J + q.directBudget J) ∧
    (m ≤ 1 → q.allMarks J + 0.646 ≤ B.completionCap J + q.directBudget J) := by
  dsimp only
  obtain ⟨U,hu,top⟩ := exists_max_image (q.marked J) (q.height J) hm
  have pair := b.direct_pair_price hx hq hu
  have total := markSum_height hx hq b.g
  have count : ∑ Z ∈ q.marked J, q.height J Z ≤ ((q.marked J).card:ℝ)*q.height J U := by
    simpa using sum_le_sum (s:=q.marked J) (f:=q.height J) (g:=fun _ => q.height J U) top
  obtain ⟨lo,hi⟩ := q.height_range hx hq b.g.rel.1 U
  have intercept : 0.646 ≤ 2*(Paths.Price.cap:ℝ) ∧
      0.400 + 0.836*(Column.ell:ℝ) ≤ 2*(Paths.Price.cap:ℝ) := by
    norm_num [Paths.Price.cap,Paths.Price.L,Paths.Price.τ,Paths.Price.eps,Paths.Price.Λ,
      Column.f,Column.v,Column.zeta,Column.mu,Column.rho,Column.ell]
  constructor
  · intro m
    have bound : ((q.marked J).card:ℝ) ≤ 2 := by exact_mod_cast m
    linarith only [pair,total,count,hi,intercept.2,mul_le_mul_of_nonneg_right bound lo]
  intro m
  have bound : ((q.marked J).card:ℝ) ≤ 1 := by exact_mod_cast m
  linarith only [pair,total,count,lo,intercept.1,mul_le_mul_of_nonneg_right bound lo]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem mark_limits (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (b : q.Straight (B.heavy J) T J)
    (hm : (q.marked J).Nonempty) (h : 0 < P.localGap A G J) :
    let p := (q.isolates J).card
    let m := (q.marked J).card
    (m ≤ 2 → 160*p+400 < 209*P.failures J) ∧
    (m ≤ 1 → 160*p+646 < 209*P.failures J) := by
  dsimp only
  have charge := P.pole_funding A G hx hq hs hf hsat b.g b.zero
  obtain ⟨two,one⟩ := b.mark_surplus hx hq hm
  constructor
  · intro m
    have bound : 160*((q.isolates J).card:ℝ)+400 < 209*(P.failures J:ℝ) :=
      by linarith only [charge,h,two m]
    exact_mod_cast bound
  intro m
  have bound : 160*((q.isolates J).card:ℝ)+646 < 209*(P.failures J:ℝ) :=
    by linarith only [charge,h,one m]
  exact_mod_cast bound

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.mark_limits
