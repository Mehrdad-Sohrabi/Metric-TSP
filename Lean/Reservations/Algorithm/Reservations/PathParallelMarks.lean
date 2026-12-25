import Reservations.PathParallelPressure
import Reservations.PathParallelRefund

/-!
# Marked ends in a block of three or more parallel strings

A marked terminal has exactly three usable neighbours. Each string
supplies a different ordinary neighbour. The ordered-test bound at
these neighbours yields a missing-incidence lower bound even with one
mark. For two marks we use all of the interior cuts.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U V : Piece n}

theorem parallel_neighbors (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (hv : V ∈ q.marked J) :
    usable R.graph J V ⊆ J ∩ q.ordinary := by
  have hu := q.mark_terminal_base J hv
  choose! f hf h using fun A (ha : A ∈ q.strings J) => q.touches_terminal hj.1 ht ha hu
  have ho (A) (ha : A ∈ q.strings J) : f A ∈ J ∩ q.ordinary := component_sub ha (hf A ha)
  have hs : (q.strings J).image f ⊆ usable R.graph J V := by
    intro Y hy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
    exact mem_usable.mpr ⟨(mem_inter.mp (ho _ ha)).1,(h A ha).symm⟩
  have hi : Set.InjOn f (q.strings J) := by
    intro A ha B hb eq
    exact (component_eq ha (hf A ha)).trans (by rw [eq,← component_eq hb (hf B hb)])
  have he := eq_of_subset_of_card_le hs (by
    rw [card_image_of_injOn hi,(mem_filter.mp hv).2.2.2.1]
    exact hm)
  rw [← he]
  exact image_subset_iff.mpr ho

theorem parallel_one_mark (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card) (hv : V ∈ q.marked J) :
    0.327 ≤ q.hardLoss J := by
  have hb := (mem_filter.mp hj.1).1
  have hf := q.blocks.sub _ hb
  have hs := q.parallel_neighbors hj ht hm hv
  have h₀ (U) (hu : U ∈ usable R.graph J V) : surcharge x U = 0 := by
    have ho := (mem_inter.mp (hs hu)).2
    have he : cutSum x U-2 ≤ Incidence.paperPolicy.y :=
      (mem_filter.mp (mem_filter.mp ho).1).2.2.2.2.1
    simp only [surcharge,Incidence.Policy.threshold,ite_eq_left (he.trans Incidence.paperPolicy.small),
      sub_self]
  have h₁ : surcharge x V = 0 := by
    simp only [surcharge,Incidence.Policy.threshold,
      ite_eq_left ((q.at_mark_small hv).trans Incidence.paperPolicy.small),sub_self]
  have h (U) (hu : U ∈ usable R.graph J V) :
      1 - (Column.f:ℝ) - q.loss U ≤ pairSum x V U := by
    have hd := q.raw_deficit hx hq hj.1 (hs hu) (usable_symm (mem_filter.mp hv).1 hu)
    rw [h₁,face,pairSum_comm] at hd
    linarith only [hd,min_le_right (1:ℝ) (pairSum x V U)]
  have hh := sum_le_sum h
  rw [sum_sub_distrib,sum_const,(mem_filter.mp hv).2.2.2.1,nsmul_eq_mul,Nat.cast_ofNat] at hh
  have hg := sum_le_sum_of_subset_of_nonneg (q.usable_neighbors hf V)
    (f := pairSum x V) (fun _ _ _ => pairSum_nonneg hx.1 _ _)
  have he : (∑ U ∈ q.neighbors V, pairSum x V U) = cutSum x V - q.loss V := by
    rw [loss,sub_sub_cancel]
    rfl
  rw [he] at hg
  have hd := q.mark_delta hx hq hj.1 hv
  rw [delta,sum_eq_zero h₀] at hd
  have hy := q.at_mark_small hv
  change cutSum x V-2 ≤ (Column.y:ℝ) at hy
  have hcost := sum_le_sum_of_subset_of_nonneg hs (f := q.loss)
    (fun _ hi _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hi).2))
  rw [q.hard_eq hj,blockLosses]
  norm_num [Incidence.paperPolicy,Column.f,Column.y] at hh hd hy
  linarith only [hh,hg,hd,hy,hcost]

theorem parallel_all_marks (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card)
    (hall : (q.marked J).card = 2) :
    1.43 ≤ q.hardLoss J := by
  have he := eq_of_subset_of_card_le (q.mark_terminal_base J) (by omega)
  have hf := q.blocks.sub _ (mem_filter.mp hj.1).1
  have h (V) (hv : V ∈ q.terminals J) :
      (∑ U ∈ J ∩ q.ordinary, q.bond q.F V U) ≤ 2 + (Column.y:ℝ) := by
    have h₁ := hf (mem_sdiff.mp hv).1
    have h₂ := q.at_mark_small (he.symm ▸ hv)
    change cutSum x V-2 ≤ (Column.y:ℝ) at h₂
    refine (sum_le_sum_of_subset_of_nonneg (inter_subset_left.trans hf)
      (fun _ _ _ => q.bond_nn hx ..)).trans ?_
    change q.reception q.F V ≤ _
    rw [(q.reception_full V).resolve_right (not_not.mpr h₁)]
    linarith only [h₂,q.loss_nn hx h₁]
  have h₀ := sum_le_sum h
  rw [sum_const,ht,nsmul_eq_mul,Nat.cast_ofNat] at h₀
  have h₁ := sum_le_sum (s:=q.strings J) fun _ ha => q.parallel_cut hx hj ht hm ha
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,q.sum_strings,
    sum_comm (s:=q.strings J) (t:=q.terminals J)] at h₁
  simp only [sum_strings] at h₁
  have h₂ : (3:ℝ) ≤ (q.strings J).card := by exact_mod_cast hm
  rw [q.hard_eq hj,blockLosses]
  norm_num [Column.y] at h₀
  linarith only [h₀,h₁,h₂]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.parallel_one_mark
#print axioms Reservations.Bands.Region.Schedule.parallel_all_marks
