import Reservations.PathTriadPressure

/-!
# Two marked poles in a three-terminal block
The usable edge to the isolate consumes terminal mass at each pole.
The interior cuts of two strings force a corresponding deficit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W : Piece n}
  {B : q.BlockTrees}

namespace Triad
variable (g : q.Triad J)
include g

theorem pole_mass (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ q.marked J) :
    (∑ U ∈ J ∩ q.ordinary, q.bond q.F V U) ≤ 1.72 := by
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (q.isolates J).card by rw [g.one];decide)
  have hw' := mem_sdiff.mp (mem_filter.mp hw).1
  have hc := g.marked_sub hv
  have hwv : W ∈ usable R.graph J V := usable_symm hw'.1 ((g.degree hw).symm ▸ hc)
  have h₀ := q.marked_mass hx hq g.rel.1 hv hwv
  have h₁ := q.at_mark_small hv
  change cutSum x V-2 ≤ (Column.y:ℝ) at h₁
  have h₂ := mul_nonneg (show 0 ≤ (Column.theta:ℝ) from Paths.Direct.theta_pos.le)
    (mem_filter.mp hv).2.2.2.2.le
  have he := surcharge_upper (x:=x) W
  have hF := q.blocks.sub _ (mem_filter.mp g.rel.1).1
  have hv' := hF (mem_filter.mp hv).1
  have ha : (q.indexed q.F).Adj V W := by
    obtain ⟨i,rfl⟩ := q.U_onto hv'
    obtain ⟨j,rfl⟩ := q.U_onto (hF hw'.1)
    exact q.adj_of_mem Subset.rfl (q.mem_F.mpr (mem_usable.mp hwv).2.1)
  have hs : insert W (J ∩ q.ordinary) ⊆ q.final :=
    insert_subset (hF hw'.1) (inter_subset_left.trans hF)
  have h := sum_le_sum_of_subset_of_nonneg hs (f:=q.bond q.F V) (fun _ _ _ => q.bond_nn hx ..)
  rw [sum_insert (fun h => hw'.2 (mem_inter.mp h).2),bond,ite_eq_left ha] at h
  have hh := (q.reception_full V).resolve_right (not_not.mpr hv')
  unfold reception at hh
  norm_num [Column.f,Column.theta,Column.fH,Column.y] at h₀ h₁ h₂ he
  linarith only [h₀,h₁,h₂,he,h,hh,q.loss_nn hx hv']

theorem isolate_mass (hm : 2 ≤ (q.strings J).card) (hw : W ∈ q.isolates J) :
    (∑ U ∈ J ∩ q.ordinary, q.bond q.F W U) = 0 := by
  refine sum_eq_zero fun U hu => ite_eq_right fun hadj => ?_
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ hu
  have hU : U ∈ A := cluster_self _ hu
  have hw' := mem_sdiff.mp (mem_filter.mp hw).1
  have hf := q.blocks.sub _ (mem_filter.mp g.rel.1).1 hw'.1
  rcases mem_union.mp (g.confined hm ha hU (mem_filter.mpr
    ⟨hf,q.indexed_le Subset.rfl hadj.symm⟩)) with h|h
  · exact hw'.2 (mem_inter.mp (component_sub ha h)).2
  exact (mem_sdiff.mp h).2 hw

theorem both_marks (hx : x ∈ subtourLP n) (hq : q.Full) (hm : 2 ≤ (q.strings J).card)
    (hall : (q.marked J).card = 2) : 0.56 ≤ q.hardLoss J := by
  have he := eq_of_subset_of_card_le g.marked_sub (g.two.le.trans hall.ge)
  have h₀ := sum_le_sum (s:=q.marked J) (fun V hv => g.pole_mass hx hq hv)
  rw [sum_const,hall,nsmul_eq_mul,Nat.cast_ofNat,he] at h₀
  have h₁ := sum_le_sum (s:=q.strings J) fun _ ha => g.cut hx hm ha
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,q.sum_strings,
    sum_comm (s:=q.strings J) (t:=q.terminals J)] at h₁
  simp only [sum_strings] at h₁
  rw [← sum_sdiff (show q.isolates J ⊆ q.terminals J from filter_subset _ _)
    (f:=fun V => ∑ U ∈ J ∩ q.ordinary, q.bond q.F V U),
    sum_eq_zero (s:=q.isolates J) (fun _ hw => g.isolate_mass hm hw),← poles] at h₁
  have h₂ : (2:ℝ) ≤ (q.strings J).card := by exact_mod_cast hm
  rw [q.hard_eq g.rel,blockLosses]
  linarith only [h₀,h₁,h₂]

theorem completion_mark (hx : x ∈ subtourLP n) (hq : q.Full) (B : q.BlockTrees)
    (hm : 1 ≤ (q.marked J).card) : 0.428 ≤ B.completionCap J := by
  have hc := g.components (B.basis _ (mem_filter.mp g.rel.1).1)
  refine le_trans ?_ (captured_direct (B:=B) hx hq g.rel)
  have hp : (1:ℝ) ≤ (q.marked J).card := by exact_mod_cast hm
  rw [directCount,spare,endPenalty,g.three,g.one,hc]
  push_cast
  rw [max_eq_right (show 0 ≤ 2+((q.marked J).card:ℝ)-3 by linarith only [hp])]
  rw [max_eq_right (by linarith only [hp])]
  linarith only [hp]

end Triad
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Triad.both_marks
