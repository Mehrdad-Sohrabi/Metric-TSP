import Reservations.SpokeAdvanceFeasible

/-! Account for the original edited tree exactly once, separating
the labels kept by the physical graph, omitted labels, and retained
ordinary attachments returned for repricing. -/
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

theorem removed_eq :
    𝕋 = omittedLinks J A h T ∪ drops J A hh hT W := by
  ext e
  constructor
  · intro mem
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp mem
    obtain ⟨b,miss⟩ := mem_sdiff.mp m
    by_cases gone : discard J A h e
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp b).1,gone⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,hj,mem_sdiff.mpr ⟨mem_filter.mpr ⟨b,gone⟩,miss⟩⟩)
  intro mem
  rcases mem_union.mp mem with old|new
  · exact discard_removed J A hh hT W (mem_filter.mp old).1 (mem_filter.mp old).2
  obtain ⟨j,hj,m⟩ := mem_biUnion.mp new
  obtain ⟨p,miss⟩ := mem_sdiff.mp m
  exact mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨(mem_filter.mp p).1,miss⟩⟩

theorem removed_balance :
    (networks J A hh hc hT).reductions + (∑ i ∈ used J A hh, forfeited W i) -
      (∑ e ∈ 𝕋, δ e) = orderedCost J A hh hc hT W := by
  have dis : Disjoint (omittedLinks J A h T) (drops J A hh hT W) :=
    disjoint_left.mpr fun _ p q => (drop_info J A hh hT W q).2.1 (mem_filter.mp p).2
  rw [removed_eq,sum_union dis,←sub_sub,balance,orderedCost]

theorem removed_plain (v : Valid (ℱ) Y) : 𝕋 ⊆ plain (ℱ) Y := by
  intro e he
  obtain ⟨j,_,mem⟩ := mem_biUnion.mp he
  obtain ⟨tree,band,price⟩ := mem_filter.mp (mem_sdiff.mp mem).1
  by_cases zero : L.stage e = 0
  · exact plain_mem.mpr (FinalRefund.high_edited (j:=j) v (mem_filter.mpr
      ⟨tree,zero,band,price zero⟩))
  exact plain_active v tree (Nat.pos_of_ne_zero zero)

theorem retained_stage (he : e ∈ ℛ i) : L.stage e = i.val + 1 :=
  (mem_filter.mp (mem_inter.mp (mem_sdiff.mp he).1).2).2

theorem kept_cost (v : Valid (ℱ) Y) :
    cost (δ) (protectedLabels (ℱ) Y) + (∑ e ∈ fixed J A hh hT W hc Y, δ e) +
      (∑ e ∈ 𝕋, δ e) + (∑ i ∈ 𝕆, ∑ e ∈ ℛ i, δ e) ≤ cost (δ) ((ℱ).edited Y) := by
  let K := fixed J A hh hT W hc Y
  let U := (𝕆).biUnion (ℛ)
  have sub : K ∪ 𝕋 ∪ U ⊆ plain (ℱ) Y := by
    intro e he
    rcases mem_union.mp he with h|h
    · rcases mem_union.mp h with h|h
      · exact (mem_sdiff.mp (mem_filter.mp h).1).1
      exact removed_plain J A hh hT W hc Y v h
    obtain ⟨i,_,m⟩ := mem_biUnion.mp h
    exact plain_active v (mem_inter.mp (mem_sdiff.mp m).1).1
      (by rw [retained_stage J A hh hT W m]; omega)
  have dK : Disjoint K (𝕋) :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2
  have dU : Disjoint (K ∪ 𝕋) U := by
    refine disjoint_left.mpr fun e he hu => ?_
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hu
    rcases mem_union.mp he with h|h
    · exact (mem_filter.mp h).2 ⟨i,hi,retained_stage J A hh hT W mem⟩
    exact (mem_sdiff.mp mem).2 h
  have distinct : ∀ i ∈ 𝕆, ∀ k ∈ 𝕆, i ≠ k → Disjoint (ℛ i) (ℛ k) := by
    intro i _ k _ ne
    exact disjoint_left.mpr fun _ a b => ne (Fin.ext (Nat.succ.inj
      ((retained_stage J A hh hT W a).symm.trans (retained_stage J A hh hT W b))))
  have paid := sum_le_sum_of_subset_of_nonneg (f:=δ) sub
    (fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _))
  rw [sum_union dU,sum_union dK,show U = (𝕆).biUnion (ℛ) from rfl,sum_biUnion distinct] at paid
  simpa only [add_assoc] using (add_le_add
    (le_refl (cost (δ) (protectedLabels (ℱ) Y))) paid).trans (plain_cost hc (ℱ) Y)

theorem extra_cost :
    cost (δ) (extra J A hh hc hT (ℵ)) ≤
      (∑ e ∈ fixed J A hh hT W hc Y, δ e) + ∑ i ∈ 𝕆, ∑ e ∈ B.more i, δ e := by
  let K := fixed J A hh hT W hc Y
  let U := (𝕆).biUnion B.more
  have distinct : ∀ i ∈ 𝕆, ∀ k ∈ 𝕆, i ≠ k → Disjoint (B.more i) (B.more k) := by
    have st {i : Fin L.m} {e} (mem : e ∈ B.more i) : L.stage e = i.val+1 :=
      (mem_filter.mp ((B.paid i).valid (mem_insert_of_mem (mem_insert_of_mem mem)))).2
    intro i _ k _ ne
    exact disjoint_left.mpr fun _ a b => ne (Fin.ext (Nat.succ.inj ((st a).symm.trans (st b))))
  have nn : ∀ e, 0 ≤ δ e := fun e => (hc.nonneg e).trans (d.adjusted_ge _)
  have sub := sum_le_sum_of_subset_of_nonneg (f:=δ)
    (filter_subset (fun a => ¬a.IsDiag ∧ ¬localLow (ℱ) a ∧ ¬potential J A h a) (K ∪ U))
    (fun e _ _ => nn e)
  refine sub.trans ?_
  rw [← sum_biUnion distinct]
  exact (le_add_of_nonneg_right (sum_nonneg (s:=K ∩ U) fun e _ => nn e)).trans_eq
    sum_union_inter

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.kept_cost
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.extra_cost
