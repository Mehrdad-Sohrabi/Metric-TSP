import Reservations.SpokeAdvanceBlocks

/-! The reserved toll pays every omission at a selected site, including
all additional omissions in the ordered extension. The only remaining
positive debits are low secondary links at unselected steps. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {i : Fin L.m}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "μ" => Windows.floorPrice d
open PriorityRefund
local notation "𝑋" => total J A hh hT W
local notation "𝑑" => debit J A hh hT W

omit [NeZero n] in
/-- The represented sites are a subset of the selected sites. -/
theorem FinalRefund.selected (j : ℤ) : usedAt (A j) hh ⊆ (A j).P.sites := by
  intro i hi
  obtain ⟨e,he,_,rfl⟩ := (used_iff A hh).mp hi
  exact ((A j).P.mem_contacts.mp he).1


omit [NeZero n] in
private theorem forfeited_cap (i : Fin L.m) :
    forfeited W i ≤ unitAt L i * ((L.trial i).z + Bands.ratio) ∧
    forfeited W i ≤ unitAt L i * (L.trial i).z + Windows.clipped d (W.plan.b i) - unitAt L i := by
  obtain ⟨lo,up,_,_⟩ := W.limits_prices i
  have sec : unitAt L i ≤ d.adjusted (c (W.plan.b i)) :=
    (d.adjusted_window (W.second_window i).1 (W.second_window i).2).1
  have price : unitAt L i ≤ d.adjusted (c (W.plan.alt i)) :=
    (d.adjusted_window (W.repair_window i).1 (W.repair_window i).2).1
  have nn : 0 ≤ 1 - (L.trial i).z := by
    rw [← W.rate i,Plan.rate,sub_sub_cancel]
    exact sum_nonneg fun _ _ => hx.1 _
  have left := mul_le_mul_of_nonneg_left (le_min lo price) nn
  have right := mul_le_mul_of_nonneg_left (le_min sec price) nn
  rw [forfeited,Slot.original_save,W.rate]
  change d.adjusted (c (W.plan.a i)) ≤ unitAt L i * (1+Bands.ratio) at up
  change (1-(L.trial i).z) * unitAt L i ≤ _ at left
  constructor
  · refine (min_le_left _ _).trans ?_
    unfold save Windows.clipped
    linarith only [left,up]
  refine (min_le_right _ _).trans ?_
  unfold save Windows.clipped
  linarith only [right]

namespace PriorityRefund
theorem principal_paid (hj : j ∈ J) (gone : W.plan.b i ∈ 𝑋 j) :
    i ∈ usedAt (A j) hh := by
  obtain ⟨base,miss⟩ := mem_sdiff.mp gone
  have level := d.strict_price.injective ((L.stage_spec (W.second i).1).1.1.symm.trans
    (mem_filter.mp base).2.1)
  have mem : i ∈ used J A hh := by
    by_contra off
    have fixed : ¬discard J A h (W.plan.b i) := by
      rintro ⟨k,bad⟩
      have eq := Fin.ext (Nat.succ.inj (bad.1.symm.trans (W.second i).1))
      subst k
      exact off (claimed bad)
    exact essential J A hh hT W off (.inr rfl)
      (mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨mem_filter.mpr ⟨base,fixed⟩,miss⟩⟩)
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp mem
  exact ((used_level A hh hk).symm.trans level) ▸ hk

theorem debit_bound (i : Fin L.m) (j : ℤ) :
    𝑑 j i ≤ μ j * h * (L.step i).increase (L.site i) +
      (if W.plan.b i ∈ 𝑋 j then max 0 (ceiling d j h - δ (W.plan.b i)) else 0) := by
  let S := (𝑋 j).filter fun e => L.stage e = i.val+1
  let f := fun e => max 0 (ceiling d j h - δ e)
  let R := S.erase (W.plan.b i)
  have size : R.card ≤ (L.step i).increase (L.site i) := by
    apply extra_bound hT W
    intro e he
    obtain ⟨diff,hs⟩ := mem_erase.mp he
    obtain ⟨mem,st⟩ := mem_filter.mp hs
    exact ⟨(mem_filter.mp (mem_sdiff.mp mem).1).1,st,
      fun eq => mate_retained J A hh hT W i j (eq ▸ mem),diff⟩
  have second : (∑ e ∈ R, f e) ≤ μ j * h * (L.step i).increase (L.site i) := by
    have nn := mul_nonneg (Windows.floor_pos d j).le hh.1.le
    refine le_trans (b:=∑ _e ∈ R, μ j * h) (sum_le_sum ?_) ?_
    · intro e he
      have inband := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_of_mem_erase he)).1).1).2.1
      have lo : μ j ≤ δ e := (d.adjusted_window (d.band_eq.mp inband).1 (d.band_eq.mp inband).2).1
      exact max_le nn (by rw [ceiling]; linarith only [lo])
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) nn
  rw [debit,←sum_filter]
  by_cases gone : W.plan.b i ∈ 𝑋 j
  · have mem : W.plan.b i ∈ S := mem_filter.mpr ⟨gone,(W.second i).1⟩
    rw [ite_eq_left gone,← sum_erase_add S f mem]
    exact add_le_add second le_rfl
  have off : W.plan.b i ∉ S := fun p => gone (mem_filter.mp p).1
  rw [ite_eq_right gone,add_zero]
  unfold R at second
  rw [erase_eq_of_notMem off] at second
  exact second

theorem selected_paid (hj : j ∈ J) (hs : i ∈ (A j).P.sites) :
    𝑑 j i ≤ μ j * Rows.toll L h i +
      (if i ∈ usedAt (A j) hh then unitAt L i * h - forfeited W i else 0) := by
  let q : ℝ := (L.step i).increase (L.site i)
  have pos := (Windows.floor_pos d j).le
  have rat : h ≤ Bands.ratio := hh.2.trans (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho])
  have eq : unitAt L i = μ j := by rw [unitAt,(A j).level _ hs]
  have cap := mul_le_mul_of_nonneg_left rat pos
  have ex := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (q-1)) (mul_nonneg pos hh.1.le)
  obtain ⟨mate,link⟩ := forfeited_cap W i
  rw [eq] at mate link ⊢
  apply (debit_bound J A hh hT W i j).trans
  rw [Rows.toll]
  unfold q at ex
  by_cases gone : W.plan.b i ∈ 𝑋 j
  · rw [ite_eq_left gone,ite_eq_left (principal_paid J A hh hT W hj gone),ceiling]
    rw [add_comm _ (max _ _),← le_sub_iff_add_le]
    exact max_le (by linarith only [mate,ex]) (by linarith only [link,cap,ex])
  rw [ite_eq_right gone]
  split
  · linarith only [mate,ex]
  linarith only [cap,ex,mul_nonneg pos (L.nonnegative i).1]

theorem ordered_secondary :
    orderedCost J A hh hc hT W ≤ ∑ j ∈ J, ∑ i ∈ (A j).P.sitesᶜ, 𝑑 j i := by
  have all := ordered_debit J A hh hc hT W
  rw [unusedToll,group_used,group_used,sum_comm (s:=univ),sum_mul] at all
  have localpay (j : ℤ) (hj : j ∈ J) :
      (∑ i, 𝑑 j i) ≤ μ j * (bundle J A hh hc hT j).row.charges +
        ((∑ i ∈ usedAt (A j) hh, unitAt L i)*h - ∑ i ∈ usedAt (A j) hh, forfeited W i) +
        ∑ i ∈ (A j).P.sitesᶜ, 𝑑 j i := by
    rw [← sum_add_sum_compl (A j).P.sites,Rows.charges,(bundle J A hh hc hT j).sites]
    apply add_le_add_left
    have paid := sum_le_sum fun i (hi : i ∈ (A j).P.sites) => selected_paid J A hh hT W hj hi
    rw [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (FinalRefund.selected A hh j),sum_sub_distrib,←sum_mul] at paid
    exact paid
  have total := sum_le_sum localpay
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib] at total
  rw [←sum_coe_sort J (fun j => μ j * (bundle J A hh hc hT j).row.charges)] at total
  change orderedCost J A hh hc hT W +
    ((∑ j : ↥J, μ j.val * (bundle J A hh hc hT j).row.charges) - _) + _ ≤ _ at all
  linarith only [all,total]

end PriorityRefund
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.selected_paid
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.ordered_secondary
