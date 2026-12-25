import Reservations.CloudKruskalPurchaseCount
import Reservations.CloudJointSlots
import Reservations.CloudSecondaryBilling
import Reservations.SpokeAdvanceBlocks
import Reservations.PairPremiumMargin
import Reservations.Edits

/-! Pricing the dynamic benchmark. At a principal site both original
labels and the original income remain in place. At an ordinary secondary
site, buy the quotient slots and apply the class reduction refund once
for each omitted attachment. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Incidence Incidence.Plan
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}
open Spokes
local notation "picks" => Assembly.Discount.Cutoff.Quotient.bought
local notation "oldSet" => Assembly.Discount.Cutoff.Quotient.old
local notation "δ" => Windows.clipped d

variable (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
  (hc : IsMetric c) (valid : L.CablesValid A ext) {Q : Labels n}

theorem tree_base_eq : W.baseTree = T.filter (fun e => L.stage e = 0) := by
  ext e
  rw [baseTree,mem_filter,Multiset.mem_toFinset,mem_filter]
  change _ ↔ (e ∈ T.val ∧ _)
  rw [←W.full,Incidence.Plan.full,Multiset.mem_add,Multiset.mem_add]
  refine ⟨fun h => ⟨.inl (.inl h.1),h.2⟩,?_⟩
  rintro ⟨(h|h)|h,zero⟩
  · exact ⟨h,zero⟩
  · obtain ⟨i,_,rfl⟩ := mem_copies.mp h
    rw [(W.mate i).1] at zero
    omega
  obtain ⟨i,_,rfl⟩ := mem_copies.mp h
  rw [(W.second i).1] at zero
  omega

include hT in
theorem tree_split (f : Label n → ℝ) :
    (∑ e ∈ W.baseTree, f e) + (∑ i, ∑ e ∈ oldSet L T i, f e) = ∑ e ∈ T, f e := by
  have away : T \ W.baseTree = univ.biUnion (entireStage L T) := by
    ext e
    constructor
    · intro h
      obtain ⟨tree,miss⟩ := mem_sdiff.mp h
      rcases L.stage_cases e with zero|⟨i,s⟩
      · exact (miss (W.tree_base_eq.symm ▸ mem_filter.mpr ⟨tree,zero⟩)).elim
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨tree,s⟩⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨tree,s⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨tree,?_⟩
    rw [W.tree_base_eq]
    intro h
    rw [(mem_filter.mp h).2] at s
    omega
  have dis : ((univ : Finset (Fin L.m)) : Set _).PairwiseDisjoint (entireStage L T) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun e a b => ne ?_
    exact Fin.ext (Nat.succ.inj ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  have sub : W.baseTree ⊆ T := by rw [W.tree_base_eq]; exact filter_subset _ _
  have s := sum_sdiff sub (f:=f)
  rw [away,sum_biUnion (by exact dis),add_comm] at s
  simp_rw [data_stage hT] at s
  exact s

include hT in
theorem principal_only (hi : L.Principal i) : W.secondary i = ∅ := by
  have nod : (W.plan.G + copies univ W.plan.a + copies univ W.plan.b).Nodup := by
    rw [←Incidence.Plan.full,W.full]
    exact T.nodup
  have cap := PriorityRefund.extra_bound hT W (i:=i) (W.secondary i) (by
    intro e he
    have h := Multiset.mem_toFinset.mp (mem_filter.mp he).1
    refine ⟨?_,(mem_filter.mp he).2,?_,?_⟩
    · change e ∈ T.val
      rw [←W.full,Incidence.Plan.full,Multiset.mem_add,Multiset.mem_add]
      exact .inl (.inl h)
    · intro eq
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp
        (Multiset.nodup_add.mp nod).1).2.2 h (mem_copies.mpr ⟨i,mem_univ _,eq.symm⟩)
    intro eq
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp nod).2.2
      (Multiset.mem_add.mpr (.inl h)) (mem_copies.mpr ⟨i,mem_univ _,eq.symm⟩))
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (cap.trans hi.le))

include hT hc valid in
theorem row_price (i : Fin L.m) :
    (∑ e ∈ W.leftover A ext i, δ e) +
      (δ (W.row A ext i).mate + δ (W.row A ext i).link - (W.row A ext i).saving) +
      1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ) ≤
    (∑ e ∈ oldSet L T i, δ e) - W.plan.oldIncome x (δ) i +
      (if L.Principal i then 0 else W.balance i + W.unspent i) := by
  have eq : forfeited W i = W.plan.oldIncome x (δ) i := Slot.original_save W i
  by_cases hi : L.Principal i
  · have clear : W.shed A ext i = ∅ := Subset.antisymm
      ((W.shed_sub A ext i).trans (W.principal_only hT hi).subset) (empty_subset _)
    have ne : W.plan.a i ≠ W.plan.b i := by
      intro e
      have h := congrArg L.kind e
      rw [(W.mate i).2.1,(W.second i).2.1] at h
      omega
    rw [row,leftover,ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,clear,←data_stage hT,
      W.entire_stage_eq,W.principal_only hT hi,union_empty,sum_insert (by simpa using ne),
      sum_singleton,sum_empty,card_empty,Nat.cast_zero,Slot.original_save]
    simp only [mul_zero,zero_add,add_zero]
    exact le_rfl
  rw [row,leftover,ite_eq_right hi,ite_eq_right hi,ite_eq_right hi]
  have h := (W.purchased A ext i).premium_refund hc (W.order_count hT valid i).le
  have hno : (W.order A ext i).link ∉ W.more A ext i :=
    fun h => (W.purchased A ext i).no_link h rfl
  rw [Assembly.Discount.Cutoff.Quotient.bought,sum_insert (W.purchased A ext i).no_current,
    sum_insert hno,eq] at h
  change _ + 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ) ≤ _ at h
  linarith only [h]

include hT hc valid in
theorem dynamic_benchmark (h : ℝ) (sub : Q ⊆ W.baseTree)
    (paid : (∑ i ∈ A, L.adjustedUnit i * (1 + h)) ≤
      (∑ e ∈ Q, δ e) + ∑ i, 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ)) :
    (∑ i ∈ A, L.adjustedUnit i * (1 + h)) + cost (δ) (W.starting A ext Q) +
      (∑ i, (δ (W.row A ext i).mate + δ (W.row A ext i).link - (W.row A ext i).saving)) ≤
    W.plan.oldPrice x (δ) +
      ∑ i, if L.Principal i then 0 else W.balance i + W.unspent i := by
  have rows := sum_le_sum (s:=univ) fun i _ => W.row_price hT hc valid i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib] at rows
  have cut := sum_sdiff sub (f:=δ)
  have total := W.tree_split hT (δ)
  rw [starting,cost_add,Exterior.Exchange.cost_sum,Incidence.Plan.oldPrice,W.full]
  change _ + ((∑ e ∈ W.baseTree \ Q, δ e) + ∑ i, ∑ e ∈ W.leftover A ext i, δ e) + _ ≤
    ((∑ e ∈ T, δ e) - _) + _
  rw [sum_sub_distrib]
  linarith only [rows,paid,cut,total]

end Reservations.Bands.Schedules.Realized
#print axioms Reservations.Bands.Schedules.Realized.dynamic_benchmark
