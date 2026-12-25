import Reservations.JointSpokeTotal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Keep part of the unused increment allowance on active primary sites. -/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 2900000
set_option maxRecDepth 6900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)

def mateSpoke (i : Fin L.m) :=
  if i ∈ activeSpokes L rx ∧ (L.step i).increase (L.site i) = 0 then
    L.price i * (0.8 * highUnused L rx i)
  else 0

theorem mateSpoke_nonneg (i : Fin L.m) (full : (L.localPlan (L.site i)).Full) :
    0 ≤ mateSpoke L rx i := by
  rw [mateSpoke]
  split
  next h =>
    exact mul_nonneg (sitePrice_nonneg L i)
      (mul_nonneg (by norm_num) (highUnused_nn L rx i (mem_filter.mp h.1).2.1 full))
  exact le_rfl

theorem selected_line_mate (i : Fin L.m) (h : highSingle L i) (full : (L.localPlan (L.site i)).Full)
    (hz : 0.61 ≤ (L.trial i).z) (pos : 0 < spokeSaving L rx i) (active : i ∈ activeSpokes L rx)
    (pri : (L.step i).increase (L.site i) = 0) :
    item L rx i + mateSpoke L rx i ≤ Spokes.s7 L (L.price i) (highLargeInc L) i := by
  have hs : highSecond L i = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have h1 := (L.localPlan _).branch_strong hx full (L.in_plan i) hh
    exact zero_ne_one (((L.localPlan _).sideCredit_primary hx (L.in_plan i) pri).symm.trans h1)
  have hd : debit L i = 0 := by simp [debit,hs]
  have b := spare L rx i h hz
  rw [hd,sub_zero] at b
  have nn := highUnused_nn L rx i h full
  have he : η ≤ 0.2 := by
    unfold η
    norm_num [Column.u,Column.cQ]
    linarith only [upper_height]
  have lower := basic_price (I := available L i) hz pos (spokeSaving_eq L rx i).le
    (le_refl 0) (by rw [sub_self,mul_zero])
  have pr := (mul_le_mul_of_nonneg_left b eta_range.1).trans
    (mul_le_mul_of_nonneg_right he nn)
  have eq : η*((cQ:ℝ)*(available L i-highLargeInc L i)) =
      face (L.trial i).z (available L i) - face (L.trial i).z (highLargeInc L i) := by
    unfold η face
    rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num [Column.cQ] : (cQ:ℝ) ≠ 0)]
    ring
  have charge := charge_bound L rx i h full hz
  rw [hd,min_eq_right nn] at charge
  rw [item,mateSpoke,ite_eq_left ⟨active,pri⟩,omitted_term,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sitePrice_nonneg L i)
  linarith only [eq,pr,lower,charge,spokeSaving_eq L rx i,line_estimate L rx i hz]

end Reservations.Assembly.Discount
#print axioms Reservations.Assembly.Discount.selected_line_mate
