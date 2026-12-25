import Reservations.SiteMute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Averaged restoration after deleting unused attachments
A muted child contributes zero to both the physical restoration and
the corresponding scalar term.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C
variable (stop : Piece n → Prop)
local notation "𝚂" => muteUnit C L hc hK (T:=T) root stop

def muteRefund (U : Piece n) := if root ∈ U then 0 else uncharged L root stop U
theorem mute_restored_le :
    (∑ U ∈ univ.image (paperTail C (T := T)),
      𝚂 U * restore (cutSum (splitPoint x root) U - 2)) ≤
      Grid.bill hc d.u (𝔼).removals (muteRefund L root stop) := by
  let S := (univ.image (paperTail C (T := T))).filter fun U => 0 < 𝚂 U
  let A := Grid.active hc d.u (𝔼).removals
  let f := fun U => 𝚂 U * restore (cutSum (splitPoint x root) U - 2)
  have hsub : S ⊆ A.image Family.lift := by
    intro U hU
    obtain ⟨V,hv,h,_,_⟩ := tail_active C 𝔼 hc hK root ((mem_filter.mp hU).2.trans_le (mute_le C L hc hK root stop U))
    exact mem_image.mpr ⟨V,hv,h⟩
  calc
    _ = ∑ U ∈ S, f U := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro U hU h
      have hn : ¬0 < 𝚂 U := fun h' => h (mem_filter.mpr ⟨hU,h'⟩)
      unfold f
      rw [le_antisymm (not_lt.mp hn) (mute_nn C L hc hK root stop _),zero_mul]
    _ ≤ ∑ U ∈ A.image Family.lift, f U := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ =>
        mul_nonneg (mute_nn C L hc hK root stop U) (restore_nn _))
    _ ≤ _ := by
      rw [sum_image lift_inj.injOn]
      refine sum_le_sum fun V hV => ?_
      unfold f
      by_cases hp : 0 < 𝚂 (Family.lift V)
      · obtain ⟨V',_,he,hr,hle⟩ := tail_active C 𝔼 hc hK root (hp.trans_le (mute_le C L hc hK root stop _))
        have he' := lift_inj he
        subst V'
        have hnot : ¬ muted L root stop V := by
          intro h
          rw [muteUnit,ite_eq_left ((mute_lift_eq L root stop V).mpr h)] at hp
          exact (lt_irrefl _ hp)
        rw [cutSum_splitPoint_lift root _ hr,muteRefund,ite_eq_right hr,uncharged,ite_eq_right hnot,Grid.excess,
          ite_eq_right (Grid.member_info (mem_filter.mp hV).1).2]
        exact mul_le_mul_of_nonneg_right ((mute_le C L hc hK root stop _).trans hle) (restore_nn _)
      · rw [le_antisymm (not_lt.mp hp) (mute_nn C L hc hK root stop _),zero_mul]
        refine mul_nonneg (mem_filter.mp hV).2.2.le ?_
        unfold muteRefund uncharged
        split_ifs <;> first | exact le_rfl | exact restore_nn _

def afterBill (U : Piece n) :=
  if U ∈ L.removals then afterField C L root stop U else rootOrRestore x root U

theorem after_bill_sum :
    (∑ U ∈ members c, arrival hc d.u U * afterBill C L root stop U) =
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * afterField C L root stop U := by
  rw [← active_sum hc (shift_ok d) L.removals (afterBill C L root stop)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun U hU => ?_) (sum_congr rfl fun U hU => ?_)
  · rw [afterBill,ite_eq_right (mem_filter.mp hU).2.1]
  rw [afterBill,ite_eq_left (mem_inter.mp hU).2]

theorem mute_clear :
    clearedTotal C 𝔼 hc hK (T := T) root +
      (∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U * restore (cutSum (splitPoint x root) U - 2)) ≤
    2 * chargeTotal hc d.u (roots c root) +
      (Grid.bill hc d.u L.removals (rootOrRestore x root) +
        ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * afterField C L root stop U) := by
  have hs := active_sum hc (shift_ok d) (𝔼).removals (muteRefund L root stop)
  have hr := mute_restored_le C L hc hK (T:=T) root stop
  rw [empty_removals,inter_empty,sum_empty,add_zero] at hs
  rw [Grid.bill,empty_removals,hs] at hr
  rw [← after_bill_sum,clearing_identity]
  refine (add_le_add le_rfl hr).trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (root_fee_total (d := d) hc root) zero_le_two) le_rfl))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  rw [mul_left_comm (2:ℝ),← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prices_nn hc (shift_ok d) hU).1
  have hne := (member_info hU).2
  have hi := inbound_cut C (hx := hx) (T := T) hc hK U
  unfold afterBill afterField rootOrRestore rootFee muteRefund uncharged muted
  by_cases h : root ∈ U <;> by_cases hm : U ∈ L.removals <;>
    simp [h,hm,hne,Grid.excess] <;> linarith only [hi]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.mute_clear
