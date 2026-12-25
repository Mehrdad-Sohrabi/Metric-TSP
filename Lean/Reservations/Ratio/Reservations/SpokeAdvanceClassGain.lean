import Reservations.SpokeAdvanceExchange

/-! The full margin comparison at an ordinary site. The top-price
saving covers all positive gaps on the omitted labels, retaining
any gain from the increase in the best permitted reservation rate. -/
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

def increaseCredit (i : Fin L.m) :=
  unitAt L i * (1-2*Bands.ratio) * (rate (B.take i) - (L.trial i).z)

theorem gain_nn (i : Fin L.m) : 0 ≤ increaseCredit J A hh W B i :=
  mul_nonneg (mul_nonneg (Windows.floor_pos d _).le
    (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho]))
    (sub_nonneg.mpr (B.paid i).improved)

theorem holes (i : Fin L.m) :
    (old L T i \ ℛ i) =
      (𝕋).filter fun e => L.stage e = i.val+1 := by
  ext e
  constructor
  · intro he
    obtain ⟨old,away⟩ := mem_sdiff.mp he
    have mem : e ∈ 𝕋 := Classical.byContradiction fun h =>
      away (mem_sdiff.mpr ⟨old,h⟩)
    exact mem_filter.mpr ⟨mem,(mem_filter.mp (mem_inter.mp old).2).2⟩
  intro he
  obtain ⟨gone,st⟩ := mem_filter.mp he
  obtain ⟨j,_,mem⟩ := mem_biUnion.mp gone
  have tree := (mem_filter.mp (mem_sdiff.mp mem).1).1
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨tree,mem_filter.mpr
    ⟨subset_edgeFinset_of_isSpanningTree hT.tree tree,st⟩⟩,
    fun kept => (mem_sdiff.mp kept).2 (mem_filter.mp he).1⟩

theorem debit_gap (i : Fin L.m) :
    (∑ j ∈ J, 𝓓 j i) ≤
      (∑ e ∈ old L T i \ ℛ i, (top L i - δ e)) := by
  rw [holes,Finset.sum_filter,removed,sum_biUnion
    (fun i _ j _ ne => PriorityRefund.disjoint J A hh hT W i j ne)]
  refine sum_le_sum fun j _ => sum_le_sum fun e he => ?_
  split
  next st =>
    have age := (mem_filter.mp (mem_sdiff.mp he).1).2.1
    have lev := d.strict_price.injective ((L.stage_spec st).1.1.symm.trans age)
    have hi := (d.adjusted_window (d.band_eq.mp age).1 (d.band_eq.mp age).2).2
    have rat : h ≤ Bands.ratio := hh.2.trans (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho])
    rw [top,unitAt,lev]
    exact max_le (sub_nonneg.mpr hi) (sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl rat) (Windows.floor_pos d _).le) le_rfl)
  exact le_rfl

theorem debit_difference (i : Fin L.m) :
    (∑ j ∈ J, 𝓓 j i) ≤
      ((old L T i).card * top L i - ∑ e ∈ old L T i, δ e) -
      ((ℛ i).card * top L i - ∑ e ∈ ℛ i, δ e) := by
  refine (debit_gap J A hh hT W i).trans_eq ?_
  have sub : ℛ i ⊆ old L T i := sdiff_subset
  rw [sum_sdiff_eq_sub sub,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]

include hc in
theorem price_site (hi : i ∈ 𝕆) :
    changeAt J A hh hT W B i + (∑ j ∈ J, 𝓓 j i) + increaseCredit J A hh W B i ≤
      W.balance i + W.unspent i := by
  have qty := count_purchase J A hh hT W (mem_compl.mp hi) (B.paid i)
  have price := (B.paid i).price_bound hc
  have zero : 0 ≤ top L i := mul_nonneg (Windows.floor_pos d _).le
    (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho])
  have count := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr qty) zero
  rw [changeAt,increaseCredit]
  linarith only [count,price,debit_difference J A hh hT W i]

theorem full_credit (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v + (∑ i ∈ 𝕆, increaseCredit J A hh W B i) ≤
      orderedCost J A hh hc hT W - (∑ i ∈ 𝕆, ∑ j ∈ J, 𝓓 j i) +
      ∑ i ∈ 𝕆, (W.balance i + W.unspent i) := by
  have sum := sum_le_sum (s:=𝕆) fun _ hi => price_site J A hh hT W hc B hi
  rw [sum_add_distrib,sum_add_distrib] at sum
  linarith only [sum,fee_exchange J A hh hT W hc Y B v]

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.full_credit
