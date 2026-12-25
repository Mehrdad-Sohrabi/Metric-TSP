import Reservations.CloudEndBonusCore

/-! # Stacked assignments and the injective predecessor map

A skipped source targeted by a reversal receives exactly one additional
isolate contribution, irrespective of the number of reversals arriving
there. Each such source chooses a different predecessor.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Classical Finset
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α]

theorem bonus_stack {S K R I : Finset α} {peer : α → α} {rate : α → ℝ}
    {fee : α → α → ℝ} (sub : R ⊆ S)
    (nn : ∀ U ∈ K, 0 ≤ ((Column.R:ℝ)-1)+0.04775-rate U)
    (turn : ∀ V ∈ R, peer V ∈ K →
      0.00955 ≤ 0.8*max 0 (((Column.R:ℝ)-1)-rate V) +
        0.2*(((Column.R:ℝ)-1)+0.04775-rate (peer V)) +
        0.2*(∑ W ∈ I, fee (peer V) W)) :
    0.00955*((K ∩ R.image peer).card:ℝ) ≤
      (0.8*(∑ U ∈ S, max 0 (((Column.R:ℝ)-1)-rate U)) +
       0.2*(∑ U ∈ K, (((Column.R:ℝ)-1)+0.04775-rate U))) +
      (∑ W ∈ I, ∑ U ∈ K ∩ R.image peer, 0.2*fee U W) := by
  let B := K ∩ R.image peer
  choose! prev hp he using fun U (hu : U ∈ B) => mem_image.mp (mem_inter.mp hu).2
  have maps : B.image prev ⊆ S := image_subset_iff.mpr fun U hu => sub (hp U hu)
  have inj : Set.InjOn prev (↑B : Set α) :=
    fun U hu V hv eq => (he U hu).symm.trans ((congrArg peer eq).trans (he V hv))
  have old := sum_le_sum_of_subset_of_nonneg
    (f:=fun V => max 0 (((Column.R:ℝ)-1)-rate V)) maps (fun _ _ _ => le_max_left _ _)
  rw [sum_image inj] at old
  have skip := sum_le_sum_of_subset_of_nonneg
    (f:=fun V => ((Column.R:ℝ)-1)+0.04775-rate V)
    (show B ⊆ K from inter_subset_left) (fun _ hu _ => nn _ hu)
  have each (U) (hu : U ∈ B) :
      0.00955 ≤ 0.8*max 0 (((Column.R:ℝ)-1)-rate (prev U)) +
        0.2*(((Column.R:ℝ)-1)+0.04775-rate U) + 0.2*(∑ W ∈ I, fee U W) := by
    have pay := turn _ (hp U hu) (by rw [he U hu];exact (mem_inter.mp hu).1)
    rwa [he U hu] at pay
  have bill := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at bill
  have fees : (∑ W ∈ I, ∑ U ∈ B, 0.2*fee U W) =
      0.2*(∑ U ∈ B, ∑ W ∈ I, fee U W) := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_sum ..).symm
  change 0.00955*(B.card:ℝ) ≤ _ + (∑ W ∈ I, ∑ U ∈ B, 0.2*fee U W)
  rw [fees]
  linarith only [bill,old,skip]

/-- A designated set of ends receives both shares of its first ordinary
neighbor. Every other end and reversal receives one share. -/
theorem bonus_assignment {G : SimpleGraph α} {J E F R B : Finset α}
    {p peer : α → α} {loss : α → ℝ}
    (apart : Disjoint E R) (sub : B ⊆ E)
    (deg : ∀ U ∈ F, (Residual.usable G J U).card = 2)
    (nn : ∀ U ∈ F, 0 ≤ loss U)
    (ends : ∀ W ∈ E, p W ∈ F ∧ W ∈ Residual.usable G J (p W))
    (revs : ∀ W ∈ R, peer W ∈ F ∧ W ∈ Residual.usable G J (peer W))
    (alone : ∀ W ∈ B, ∀ V ∈ E, V ∈ Residual.usable G J (p W) → V = W)
    (clear : ∀ W ∈ B, p W ∉ R.image peer) :
    (∑ W ∈ E, loss (p W)) + (∑ W ∈ R, loss (peer W)) +
      (∑ W ∈ B, loss (p W)) ≤ 2*(∑ U ∈ F, loss U) := by
  let g := fun W => if W ∈ E then p W else peer W
  have atE (W) (hw : W ∈ E) : g W = p W := ite_eq_left hw
  have atR (W) (hw : W ∈ R) : g W = peer W :=
    ite_eq_right (fun h => disjoint_left.mp apart h hw)
  have data (W) (hw : W ∈ E ∪ R) : g W ∈ F ∧ W ∈ Residual.usable G J (g W) := by
    rcases mem_union.mp hw with h|h
    · rw [atE W h]
      exact ends W h
    rw [atR W h]
    exact revs W h
  have pair (U) (hu : U ∈ F) :
      ((E ∪ R).filter fun W => g W = U).card ≤ 2 := by
    rw [←deg U hu]
    refine card_le_card fun W hw => ?_
    obtain ⟨h,eq⟩ := mem_filter.mp hw
    rw [←eq]
    exact (data W h).2
  have single (W) (hw : W ∈ B) (V) (hv : V ∈ E ∪ R) (eq : g V = g W) : V = W := by
    rw [atE W (sub hw)] at eq
    rcases mem_union.mp hv with h|h
    · have vw := (data V hv).2
      rw [eq] at vw
      exact alone W hw V h vw
    rw [atR V h] at eq
    exact (clear W hw (mem_image.mpr ⟨V,h,eq⟩)).elim
  have total := bonus_fibers g loss (sub.trans subset_union_left)
    (fun W h => (data W h).1) nn pair single
  rw [sum_union apart,
    sum_congr rfl (fun W hw => congrArg loss (atE W hw)),
    sum_congr rfl (fun W hw => congrArg loss (atR W hw)),
    sum_congr rfl (fun W (hw : W ∈ B) => congrArg loss (atE W (sub hw)))] at total
  exact total

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.bonus_stack
#print axioms Reservations.Bands.Region.Schedule.bonus_assignment
