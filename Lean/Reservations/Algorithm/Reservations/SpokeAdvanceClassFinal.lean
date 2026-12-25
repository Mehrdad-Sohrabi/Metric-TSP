import Reservations.SpokeAdvanceClassGain
import Reservations.SpokeAdvancePaySelected

/-! §11, completion part of (S5). Every omitted ordinary label can
be covered at the full threshold. The quotient completion uses
only the original ordinary margin, regardless of which valid internal
edits the physical schedule selects. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
open PriorityRefund Incidence.Plan.Interleaved
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {h : ℝ} {j : ℤ} {e : Label n} {P : Fin n → Prop}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
  (hc : IsMetric c) (Y : ℤ → Piece n → Labels n) (B : Cart J A hh W)
local notation "ℱ" => family J A hh hc hT
local notation "𝕋" => removed J A hh hT W
local notation "𝕆" => others J A hh
local notation "ℛ" => retainedAt J A hh hT W
local notation "g₀" => original J A hh
local notation "σ₀" => sequence J A hh hc hT
local notation "ℨ" => (fun r => B.take (g₀ r))
local notation "ℵ" => Finset.val (additions J A hh hT W hc Y B)
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)
local notation "𝒩" => beforeOrd J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)
local notation "δ" => Windows.clipped d
local notation "ℬ" => networks J A hh hc hT
local notation "𝒮" => fixed J A hh hT W hc Y
local notation "𝓓" => debit J A hh hT W

theorem debit_zero (other : (L.site i).level ≠ j) : 𝓓 j i = 0 := by
  refine sum_eq_zero fun e he => ite_eq_right ?_
  intro st
  exact other (d.strict_price.injective ((L.stage_spec st).1.1.symm.trans
    (mem_filter.mp (mem_sdiff.mp he).1).2.1))

theorem order_bound : orderedCost J A hh hc hT W ≤ ∑ i ∈ 𝕆, ∑ j ∈ J, 𝓓 j i := by
  apply (ordered_secondary J A hh hc hT W).trans
  rw [sum_comm (s:=𝕆)]
  refine sum_le_sum fun j _ => ?_
  let S := (A j).P.sitesᶜ
  have keep : (∑ i ∈ S ∩ 𝕆, 𝓓 j i) = ∑ i ∈ S, 𝓓 j i := by
    apply sum_subset inter_subset_left
    intro i hi out
    have hit : i ∈ used J A hh := by
      by_contra off
      exact out (mem_inter.mpr ⟨hi,mem_compl.mpr off⟩)
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hit
    apply debit_zero J A hh hT W
    intro same
    have eq := (used_level A hh hl).symm.trans same
    subst l
    exact mem_compl.mp hi (FinalRefund.selected A hh j hl)
  exact keep.symm.le.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun i _ _ => debit_nonneg J A hh hT W j i))

def reprice :=
  orderedCost J A hh hc hT W + ∑ i ∈ 𝕆, changeAt J A hh hT W (cart_exists J A hh W).some i

theorem exact_reprice (v : Valid (ℱ) Y) : exactFee J A hh hc hT Y W v ≤ reprice J A hh hT W hc :=
  fee_exchange J A hh hT W hc Y (cart_exists J A hh W).some v

theorem reprice_le : reprice J A hh hT W hc ≤ ∑ i ∈ 𝕆, (W.balance i + W.unspent i) := by
  let E := (cart_exists J A hh W).some
  have site {i} (hi : i ∈ 𝕆) : changeAt J A hh hT W E i + (∑ j ∈ J, 𝓓 j i) ≤
      W.balance i + W.unspent i :=
    (le_add_of_nonneg_right (gain_nn J A hh W E i)).trans (price_site J A hh hT W hc E hi)
  have paid := sum_le_sum (s:=𝕆) fun _ hi => site hi
  rw [sum_add_distrib,add_comm] at paid
  exact (add_le_add (order_bound J A hh hT W hc) le_rfl).trans paid

theorem reprice_refund :
    reprice J A hh hT W hc + (∑ i ∈ used J A hh, (W.balance i + W.unspent i)) ≤ W.bonus := by
  rw [add_comm]
  exact (add_le_add le_rfl (reprice_le J A hh hT W hc)).trans_eq
    (sum_add_sum_compl (used J A hh) (fun i => W.balance i + W.unspent i))

theorem reprice_bonus : reprice J A hh hT W hc ≤ W.bonus :=
  (le_add_of_nonneg_right (sum_nonneg (s:=used J A hh)
    fun i _ => add_nonneg (W.balance_nonneg hc hT i) (W.unspent_nonneg i))).trans
      (reprice_refund J A hh hT W hc)

theorem completion_paid (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v ≤ W.bonus :=
  (exact_reprice J A hh hT W hc Y v).trans (reprice_bonus J A hh hT W hc)

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.reprice_refund
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.completion_paid
