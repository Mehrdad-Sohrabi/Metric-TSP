import Reservations.SiteTodayPruned
/-!
# Charging reserved, retained and omitted labels exactly once (§11)

All low internal labels keep their full multiplicity. Every ordinary
pair or second attachment is a distinct original tree edge. Links
discarded at represented sites cannot coincide with either kind of
ordinary link. These facts allow actual label prices to be subtracted
from the edited tree cost, even at zero and tied prices.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2700000
set_option maxRecDepth 9400
variable {n m : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {a : Label n}
  {F : ContactFamily L T} {Y : ℤ → Piece n → Labels n}
  (W : Realized L T) (f : Fin m → Fin L.m)
local notation "δ" => Windows.clipped d

def plain (F : ContactFamily L T) (Y : ℤ → Piece n → Labels n) :=
  ((F.edited Y).filter (fun e => ¬localLow F e)).toFinset

theorem plain_mem : a ∈ plain F Y ↔ a ∈ F.edited Y ∧ ¬localLow F a := by
  rw [plain,Multiset.mem_toFinset,Multiset.mem_filter]

theorem plain_cost (hc : IsMetric c) (F : ContactFamily L T) (Y : ℤ → Piece n → Labels n) :
    cost (δ) (protectedLabels F Y) + (∑ e ∈ plain F Y, δ e) ≤ cost (δ) (F.edited Y) := by
  let R := (F.edited Y).filter (fun e => ¬localLow F e)
  have le : (∑ e ∈ R.toFinset, δ e) ≤ cost (δ) R := by
    rw [Finset.sum_eq_multiset_sum,Multiset.toFinset_val]
    obtain ⟨S,eq⟩ := Multiset.le_iff_exists_add.mp R.dedup_le
    conv_rhs => rw [eq,cost_add]
    refine le_add_of_nonneg_right (Multiset.sum_nonneg ?_)
    intro x hx
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hx
    exact (hc.nonneg _).trans (d.adjusted_ge _)
  have eq : protectedLabels F Y + R = F.edited Y := Multiset.filter_add_not _ _
  exact (add_le_add le_rfl le).trans_eq ((cost_add _ _ _).symm.trans (congrArg (cost (δ)) eq))

def scheduled := (univ.image fun i => W.plan.a (f i)) ∪ (univ.image fun i => W.plan.b (f i))

theorem scheduled_iff : a ∈ scheduled W f ↔ assigned f W a := by
  simp only [scheduled,mem_union,mem_image,mem_univ,true_and,assigned,exists_or]

theorem scheduled_inj_a (strict : StrictMono f) : Function.Injective (fun i => W.plan.a (f i)) := by
  intro i j eq
  exact strict.injective (Fin.ext (Nat.succ.inj
    ((W.mate _).1.symm.trans ((congrArg L.stage eq).trans (W.mate _).1))))

theorem scheduled_inj_b (strict : StrictMono f) : Function.Injective (fun i => W.plan.b (f i)) := by
  intro i j eq
  exact strict.injective (Fin.ext (Nat.succ.inj
    ((W.second _).1.symm.trans ((congrArg L.stage eq).trans (W.second _).1))))

theorem scheduled_cost (strict : StrictMono f) :
    (∑ a ∈ scheduled W f, δ a) =
      ∑ i, (δ (W.plan.a (f i)) + δ (W.plan.b (f i))) := by
  unfold scheduled
  rw [sum_union,sum_image (scheduled_inj_a W f strict).injOn,
    sum_image (scheduled_inj_b W f strict).injOn,sum_add_distrib]
  refine disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,eq⟩ := mem_image.mp hf
  exact Nat.one_ne_zero ((W.second _).2.1.symm.trans ((congrArg L.kind eq).trans (W.mate _).2.1))

theorem assigned_stage (ha : assigned f W a) : ∃ i, L.stage a = (f i).val + 1 := by
  obtain ⟨i,pair|link⟩ := ha
  · exact ⟨i,pair ▸ (W.mate (f i)).1⟩
  exact ⟨i,link ▸ (W.second (f i)).1⟩

theorem assigned_tree (ha : assigned f W a) : a ∈ T := by
  obtain ⟨i,pair|link⟩ := ha
  · exact pair ▸ (W.in_tree (f i)).1
  exact link ▸ (W.in_tree (f i)).2

variable [NeZero n] {J : Finset ℤ} {A : ∀ j, Board L j}
  {hh : h ∈ Set.Ioc 0 0.07204} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
local notation "ℱ" => family J A hh hc hT

theorem plain_active (v : Valid (ℱ) Y) (tree : a ∈ T) (pos : 0 < L.stage a) :
    a ∈ plain (ℱ) Y := by
  refine plain_mem.mpr ⟨retained_active v tree pos,?_⟩
  rintro ⟨_,_,_,_,zero⟩
  exact pos.ne' zero

theorem scheduled_plain (v : Valid (ℱ) Y) : scheduled W f ⊆ plain (ℱ) Y := by
  intro e he
  have ass := (scheduled_iff W f).mp he
  obtain ⟨i,eq⟩ := assigned_stage W f ass
  exact plain_active v (assigned_tree W f ass) (by omega)

theorem scheduled_kept (off : ∀ i, f i ∉ used J A hh)
    (mem : a ∈ scheduled W f) : ¬discard J A h a := by
  obtain ⟨i,eq⟩ := assigned_stage W f ((scheduled_iff W f).mp mem)
  rintro ⟨j,bad⟩
  have same : j = f i := Fin.ext (Nat.succ.inj (bad.1.symm.trans eq))
  exact off i (same ▸ claimed bad)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.scheduled_cost
#print axioms Reservations.Assembly.Discount.Cutoff.scheduled_kept
