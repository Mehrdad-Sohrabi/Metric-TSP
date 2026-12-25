import Reservations.PathFourCut
import Reservations.PathStarExtend

/-!
# Section 6.5, exceptional inequality for three marks on four children

The nonmark's excess pays the sum of the three incident masses
after subtracting their exterior incidences. This is an actual
subtour inequality on the union of all four children.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U V : Piece n}

def markValue (J : Finset (Piece n)) (U) := q.mark U (usable R.graph J U)
def allMarks (J : Finset (Piece n)) := (Column.R:ℝ) * ∑ U ∈ q.marked J, q.markValue J U

theorem four_basic_star (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : J.card = 4) (hu : U ∈ q.marked J) :
    2-(Column.theta:ℝ) ≤ cappedStar (R:=R) J U := by
  by_cases hh : ∃ V ∈ usable R.graph J U, 1 ≤ pairSum x U V
  · obtain ⟨V,hv,hz⟩ := hh
    exact le_trans (by norm_num [Column.theta]) (q.cap_star_large hx hq hj hu hv hz)
  push Not at hh
  have eq : (∑ V ∈ usable R.graph J U, pairSum x U V) = cutSum x U - q.loss U := by
    rw [q.four_usable ht hu,← q.four_neighbors hj ht hu]
    change _ = cutSum x U - (cutSum x U - ∑ V ∈ q.neighbors U, pairSum x U V)
    ring
  rw [cappedStar,sum_congr rfl fun V hv => min_eq_right (hh V hv).le,eq]
  have h₁ := R.child_excess hx (q.final_sub
    (q.blocks.sub _ (mem_filter.mp hj).1 (mem_filter.mp hu).1))
  have h₂ : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp hu).2.2.1
  linarith only [h₁,h₂]

theorem four_weight (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : J.card = 4) (hu : U ∈ q.marked J)
    (hv : V ∈ J \ q.marked J) (low : cutSum x V - 2 ≤ Incidence.paperPolicy.aH) :
    1-(Column.f:ℝ)-2*Column.theta+2*(Column.theta:ℝ)*q.markValue J U ≤
      q.bond q.F V U - q.loss U := by
  have hne : V ≠ U := fun h => (mem_sdiff.mp hv).2 (h.symm ▸ hu)
  have hV := (mem_sdiff.mp hv).1
  have hU := (mem_filter.mp hu).1
  have hm : V ∈ usable R.graph J U := by
    rw [q.four_usable ht hu];exact mem_erase.mpr ⟨hne,hV⟩
  have hS : surcharge x V = 0 := by
    rw [surcharge,Incidence.Policy.threshold,ite_eq_left low,sub_self]
  have hb := (mem_filter.mp hj).1
  have hs := q.blocks.sub _ hb
  have he : (q.indexed q.F).Adj U V := by
    obtain ⟨i,rfl⟩ := q.U_onto (hs hU)
    obtain ⟨j,rfl⟩ := q.U_onto (hs hV)
    exact q.adj_of_mem Subset.rfl (q.mem_F.mpr (mem_usable.mp hm).2.1)
  rw [q.bond_rev,bond,ite_eq_left he]
  have hi : 0 ≤ ∑ W ∈ usable R.graph J U, surcharge x W :=
    sum_nonneg fun _ _ => surcharge_nn _
  have h₁ := q.marked_mass hx hq hj hu hm
  have h₂ : 2*(Column.theta:ℝ)*q.mark U (usable R.graph J U) =
      2*(Column.theta:ℝ)-(2*q.loss U+(cutSum x U-2)+incrementAt (R:=R) J U) := by
    unfold mark
    change 2*(Column.theta:ℝ)*(1-_/ (2*(Column.theta:ℝ))) = _
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (mul_pos (by norm_num) Paths.Direct.theta_pos).ne']
    rfl
  unfold incrementAt at h₂
  unfold markValue
  linarith only [hS,hi,h₁,h₂,R.child_excess hx (q.final_sub (hs hU))]

theorem four_small_bill (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : J.card = 4) (hm : (q.marked J).card = 3) (hv : V ∈ J \ q.marked J)
    (low : cutSum x V - 2 ≤ Incidence.paperPolicy.aH) :
    q.allMarks J ≤ 1-(Column.theta:ℝ)+((Column.R:ℝ)-1)*(4-2) := by
  have hm' : (q.marked J).Nonempty := card_pos.mp (by omega)
  have hs : q.marked J ⊆ J := filter_subset _ _
  have hd : J \ q.marked J = {V} := by
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) ?_ |>.symm
    rw [card_sdiff_of_subset hs,card_singleton,ht,hm]
  have eq : J = insert V (q.marked J) := by
    exact (sdiff_union_of_subset hs).symm.trans (by rw [hd,singleton_union])
  have hn := (mem_sdiff.mp hv).2
  have small (U) (hu : U ∈ J) : cutSum x U - 2 ≤ Incidence.paperPolicy.aH := by
    by_cases h : U ∈ q.marked J
    · exact (q.at_mark_small h).trans Incidence.paperPolicy.small
    have he : U = V := mem_singleton.mp (hd ▸ mem_sdiff.mpr ⟨hu,h⟩)
    exact he.symm ▸ low
  have cut := q.four_cut hx hq hj ht hm' small
  have eh : q.edgeExposure J = q.exposureAt J V + ∑ U ∈ q.marked J, q.loss U := by
    unfold edgeExposure
    conv_lhs => arg 1; rw [eq]
    rw [sum_insert hn]
    exact congrArg (_ + ·) (sum_congr rfl fun U hu => q.mark_exposure hj hu)
  have ev : q.exposureAt J V = cutSum x V - ∑ U ∈ q.marked J, q.bond q.F V U := by
    conv_lhs => rw [exposureAt,eq,sum_insert hn,q.bond_self,zero_add]
  have h₁ := sum_le_sum (s:=q.marked J) fun U hu => q.four_weight hx hq hj ht hu hv low
  rw [sum_add_distrib,sum_const,hm,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum,sum_sub_distrib] at h₁
  have h₂ : cutSum x V - 2 ≤ (Column.aH:ℝ) := low
  refine le_trans ?_ Paths.Price.Inactive.low
  unfold allMarks
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) Paths.Direct.theta_pos)]
  linarith only [mul_le_mul_of_nonneg_left (show
    2*(Column.theta:ℝ)*(∑ U ∈ q.marked J, q.markValue J U) ≤
      (Column.aH:ℝ)-3*(1-(Column.f:ℝ)-2*Column.theta) from
      by linarith only [cut,eh,ev,h₁,h₂]) r_pos.le]

end Reservations.Bands.Region.Schedule
