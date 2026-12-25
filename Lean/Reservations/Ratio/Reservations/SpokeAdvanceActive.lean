import Reservations.SpokeAveraged
import Reservations.SiteTodayNet

/-! For the incidence bound, count a piece only if at least one actual
spoke at the piece has premium strictly below the cutoff. Other pieces
have zero useful mass, so their losses can be discarded without changing
the physical network, forest, or switches. -/
noncomputable section
namespace Reservations.Spokes.Network
open Finset Classical
set_option maxHeartbeats 600000
variable {ι κ : Type*} {k : ℕ} {h : ℝ} (N : Network ι κ k h)

def live (K : κ) := ∃ e ∈ N.contacts, N.part e = K ∧ N.premium e < h

def restricted : Network ι κ k h :=
  { N with
    v := fun e => if N.live (N.part e) then N.v e else 0
    loss := fun K => if N.live K then N.loss K else 0
    weights := fun e he => ite_nonneg (N.weights e he) le_rfl }

theorem restricted_mass (K : κ) (t : ℝ) :
    N.restricted.mass K t = if N.live K then N.mass K t else 0 := by
  by_cases p : N.live K
  · rw [ite_eq_left p]
    refine sum_congr rfl fun e he => ?_
    have live : N.live (N.part e) := (mem_filter.mp he).2.symm ▸ p
    simp only [lowWeight,restricted,ite_eq_left live]
  rw [ite_eq_right p]
  refine sum_eq_zero fun e he => ?_
  have off : ¬ N.live (N.part e) := (mem_filter.mp he).2.symm ▸ p
  simp [lowWeight,restricted,off]

theorem restricted_timely (hs : N.Timely) : N.restricted.Timely := by
  intro K hK t ht high
  rw [restricted_mass] at high
  change 0.734 * N.deg K t + (if N.live K then N.loss K else 0) < _ at high
  by_cases live : N.live K
  · rw [ite_eq_left live,ite_eq_left live] at high
    exact hs K hK t ht high
  rw [ite_eq_right live,ite_eq_right live,add_zero] at high
  have nn : 0 ≤ N.deg K t := sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  exact (high.not_ge (mul_nonneg (by norm_num) nn)).elim

theorem restricted_bounded (hc : N.Bounded) : N.restricted.Bounded := by
  intro K hK
  change (∑ e ∈ N.contacts.filter (fun i => N.part i = K),
    if N.live (N.part e) then N.v e else 0) ≤ 2 + (if N.live K then N.loss K else 0)
  by_cases live : N.live K
  · rw [ite_eq_left live]
    exact le_trans (le_of_eq (sum_congr rfl fun e he =>
      ite_eq_left (show N.live (N.part e) from (mem_filter.mp he).2.symm ▸ live))) (hc K hK)
  rw [ite_eq_right live,sum_eq_zero]
  · norm_num
  exact fun e he => ite_eq_right ((mem_filter.mp he).2.symm ▸ live)

theorem restricted_useful : N.restricted.useful = N.useful := by
  refine sum_congr rfl fun e he => ?_
  by_cases live : N.live (N.part e)
  · simp only [restricted,ite_eq_left live]
  have ge : h ≤ N.premium e := le_of_not_gt fun lt => live ⟨e,he,rfl,lt⟩
  simp [restricted,min_eq_left ge]

theorem restricted_bound (hs : N.Timely) (hc : N.Bounded) :
    N.restricted.needed ≤ N.room + N.bonus :=
  N.restricted.schedule_bound (N.restricted_timely hs) (N.restricted_bounded hc)

theorem restricted_lost :
    N.restricted.lost = ∑ K ∈ N.pieces.filter N.live, N.loss K := by
  rw [sum_filter]
  rfl

end Reservations.Spokes.Network
