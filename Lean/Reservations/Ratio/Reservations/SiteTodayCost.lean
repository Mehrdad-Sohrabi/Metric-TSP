import Reservations.SiteTodayDisjoint
/-!
# Actual debit of the direct omissions (§11)

Subtract every omitted label at its clipped cost. The only
ordinary savings lost are those at represented sites. The price
of the retained spoke forest cancels exactly.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2800000
set_option maxRecDepth 9700
variable {n m : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {a : Label n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (f : Fin m → Fin L.m) (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "δ" => Windows.clipped d
local notation "ℵ" => Finset.val (retained J A hh hc hT f Y W)

def omittedLinks (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (T : Labels n) :=
  T.filter (discard J A h)

def uncancelled := (retained J A hh hc hT f Y W).filter
  (fun e => ¬e.IsDiag ∧ ¬localLow (ℱ) e ∧ ¬potential J A h e)

theorem omission_bound (v : Valid (ℱ) Y) (strict : StrictMono f) (off : ∀ i, f i ∉ used J A hh) :
    cost (δ) (protectedLabels (ℱ) Y) + cost (δ) (extra J A hh hc hT (ℵ)) +
      (∑ i, (δ (W.plan.a (f i)) + δ (W.plan.b (f i)))) +
      (∑ e ∈ omittedLinks J A h T, δ e) ≤ cost (δ) ((ℱ).edited Y) := by
  let X := uncancelled J A hh hc hT f Y W
  let O := omittedLinks J A h T
  let S := scheduled W f
  have sub : X ∪ S ∪ O ⊆ plain (ℱ) Y := by
    intro e he
    rcases mem_union.mp he with h|h
    · rcases mem_union.mp h with hx|hx
      · obtain ⟨mem,_,notLocal,_⟩ := mem_filter.mp hx
        exact plain_mem.mpr ⟨Multiset.mem_toFinset.mp (mem_filter.mp mem).1,notLocal⟩
      exact scheduled_plain W f v hx
    obtain ⟨mem,i,bad⟩ := mem_filter.mp h
    exact plain_active v mem (by rw [bad.1];omega)
  have hs : Disjoint X S := disjoint_left.mpr fun _ hx hm =>
    (mem_filter.mp (mem_filter.mp hx).1).2.1 ((scheduled_iff W f).mp hm)
  have ho : Disjoint (X ∪ S) O := by
    refine disjoint_left.mpr ?_
    intro e he hrem
    have gone := (mem_filter.mp hrem).2
    rcases mem_union.mp he with hx|hm
    · exact (mem_filter.mp (mem_filter.mp hx).1).2.2 gone
    exact scheduled_kept W f off hm gone
  have allowance := sum_le_sum_of_subset_of_nonneg (f:=δ) sub
    (fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _))
  rw [sum_union ho,sum_union hs,show S = scheduled W f from rfl,scheduled_cost W f strict] at allowance
  have paid := (add_le_add (le_refl (cost (δ) (protectedLabels (ℱ) Y))) allowance).trans
    (plain_cost hc (ℱ) Y)
  have eq : cost (δ) (extra J A hh hc hT (ℵ)) = ∑ e ∈ X, δ e := rfl
  rw [eq]
  simpa only [add_assoc] using paid

def forfeited (i : Fin L.m) := (Slot.original W i).saving

omit [NeZero n] in
theorem savings_total :
    ordinarySavings W.plan x (δ) = (∑ i ∈ used J A hh, forfeited W i) +
      ∑ i, forfeited W (original J A hh i) := by
  have all : ordinarySavings W.plan x (δ) = ∑ i, forfeited W i :=
    sum_congr rfl fun i _ => (Slot.original_save W i).symm
  let U := others J A hh
  have eq : (∑ i, forfeited W (original J A hh i)) = ∑ i ∈ U, forfeited W i := by
    rw [← sum_coe_sort U (forfeited W)]
    exact Equiv.sum_comp (U.orderIsoOfFin rfl).toEquiv (fun i => forfeited W i.val)
  rw [all,eq]
  exact (sum_add_sum_compl (used J A hh) (forfeited W)).symm

theorem direct_price (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v + (∑ e ∈ omittedLinks J A h T, δ e) ≤
      (ℬ).reductions + (∑ i ∈ used J A hh, forfeited W i) := by
  have feasible := direct_feasible J A hh hc hT Y W v
  apply le_trans (add_le_add (fee_le J A hh hc hT Y W v feasible) le_rfl)
  let g := original J A hh
  let M := (retained J A hh hc hT g Y W).val
  have charge := omission_bound J A hh hc hT g Y W v (original_strict J A hh) (original_off J A hh)
  change cost (δ) (protectedLabels (ℱ) Y + extra J A hh hc hT M + forestEdges J A hh) +
    (∑ i, (δ (W.plan.a (g i)) + δ (W.plan.b (g i)) - forfeited W (g i))) +
      (ℬ).reductions - (netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice) + _ ≤ _
  rw [cost_add,cost_add,exact_spokes J A hh hc hT,sum_sub_distrib,netPrice,
    savings_total J A hh W]
  dsimp only [M,g]
  linarith only [charge]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.direct_price
#print axioms Reservations.Assembly.Discount.Cutoff.omission_bound
