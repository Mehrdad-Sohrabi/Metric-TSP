import Reservations.SpokeAdvancePayment

/-! Every contact displaces one physical label, counting represented,
ordinary and final omissions only once. All displaced labels pay the
base price, and all displaced final labels pay the threshold premium. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2300000
set_option maxRecDepth 8800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "𝑋" => drops J A hh hT W
local notation "𝓚" => keep J A hh hT W
local notation "μ" => Windows.floorPrice d

def total (j : ℤ) := band L h T j \ 𝓚 j
def finals (j : ℤ) := FinalRefund.high L h T j \ 𝓚 j

theorem final_sub (j : ℤ) : finals J A hh hT W j ⊆ drop J A hh hT W j ∩ total J A hh hT W j := by
  intro e he
  obtain ⟨hi,miss⟩ := mem_sdiff.mp he
  obtain ⟨tree,zero,age,price⟩ := mem_filter.mp hi
  have b : e ∈ band L h T j := mem_filter.mpr ⟨tree,age,fun _ => price⟩
  have off : ¬discard J A h e := by
    rintro ⟨_,bad⟩
    have := bad.1
    omega
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨b,off⟩,miss⟩,mem_sdiff.mpr ⟨b,miss⟩⟩

theorem count (j : ℤ) : ((A j).data hh).forest.card ≤ (total J A hh hT W j).card := by
  have kept : 𝓚 j ⊆ band L h T j := (complete A hh hT W (discard J A h) j).choose_spec.1.trans (filter_subset _ _)
  have rank : ((A j).data hh).forest.card + (𝓚 j).card ≤ (band L h T j).card :=
    (complete A hh hT W (discard J A h) j).choose_spec.2.1
  rw [total,card_sdiff_of_subset kept]
  omega

theorem final_bound (j : ℤ) (aux : Labels n) (R : Finset (Edge L))
    (cover : ∀ a ∈ ((A j).data hh).forest, ∃ b ∈ R, b ∈ ((A j).data hh).forest ∧ a.1 = b.1 ∧
      (edgeGraph (Direct.pool L h j (FinalRefund.high L h T j ∪ aux))).Reachable
        ((A j).point a).1 ((A j).point b).1) :
    ((A j).data hh).forest.card ≤ (finals J A hh hT W j).card + R.card + aux.card := by
  let B := FinalRefund.high L h T j
  have bound := (complete A hh hT W (discard J A h) j).choose_spec.2.2.1 (B ∪ aux) R cover
  have le : (B ∩ 𝓚 j).card ≤ ((𝓚 j) ∩ (B ∪ aux)).card :=
    card_le_card (fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).2,mem_union_left _ (mem_inter.mp he).1⟩)
  have ex := card_sdiff_add_card_inter B (𝓚 j)
  have cost := card_union_le B aux
  change ((A j).data hh).forest.card ≤ (B \ 𝓚 j).card + _ + _
  change ((A j).data hh).forest.card + (𝓚 j ∩ (B ∪ aux)).card ≤ _ at bound
  omega

omit [NeZero n] in
theorem representatives {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (F : Finset ι) (key : ι → κ) :
    ∃ R ⊆ F, R.card = (F.image key).card ∧ ∀ a ∈ F, ∃ b ∈ R, key a = key b := by
  let pick := fun y : ↥(F.image key) => (mem_image.mp y.property).choose
  let R := (F.image key).attach.image pick
  refine ⟨R,?_,?_,?_⟩
  · intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact (mem_image.mp y.property).choose_spec.1
  · have inj : Function.Injective pick := by
      intro y z eq
      exact Subtype.ext ((mem_image.mp y.property).choose_spec.2.symm.trans
        ((congrArg key eq).trans (mem_image.mp z.property).choose_spec.2))
    exact (card_image_of_injective _ inj).trans card_attach
  intro a ha
  let y : ↥(F.image key) := ⟨key a,mem_image_of_mem key ha⟩
  exact ⟨pick y,mem_image_of_mem pick (mem_attach _ y),(mem_image.mp y.property).choose_spec.2.symm⟩

theorem destination_bound (j : ℤ) :
    ((A j).data hh).forest.card ≤ (finals J A hh hT W j).card +
      (Direct.destinations A hh j (FinalRefund.high L h T j)).card := by
  let E := FinalRefund.high L h T j
  obtain ⟨R,sub,card,rep⟩ := representatives ((A j).data hh).forest (Direct.destination A h j E)
  have bound := final_bound J A hh hT W j ∅ R
  rw [union_empty,card_empty,add_zero,card] at bound
  apply bound
  intro a ha
  obtain ⟨b,hb,eq⟩ := rep a ha
  have fst := congrArg Prod.fst eq
  refine ⟨b,hb,sub hb,fst,?_⟩
  have same : spanAt (Direct.pool L h j E) ((A j).point a).1 =
      spanAt (Direct.pool L h j E) ((A j).point b).1 := congrArg Prod.snd eq
  rw [←spanAt_mem,same,spanAt_mem]

theorem disjoint (i j : ℤ) (ne : i ≠ j) :
    Disjoint (total J A hh hT W i) (total J A hh hT W j) := by
  refine disjoint_left.mpr fun e hi hj => ne (d.strict_price.injective ?_)
  exact (mem_filter.mp (mem_sdiff.mp hi).1).2.1.symm.trans
    (mem_filter.mp (mem_sdiff.mp hj).1).2.1

include hc in
theorem all_savings :
    (∑ j ∈ J, ∑ e ∈ total J A hh hT W j, δ e) ≤
      (∑ e ∈ omittedLinks J A h T, δ e) + ∑ e ∈ 𝑋, δ e := by
  have distinct : Disjoint (omittedLinks J A h T) (𝑋) :=
    disjoint_left.mpr fun _ p q => (drop_info J A hh hT W q).2.1 (mem_filter.mp p).2
  rw [←sum_biUnion (fun i _ j _ ne => disjoint J A hh hT W i j ne),←sum_union distinct]
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨j,hj,mem⟩ := mem_biUnion.mp he
    obtain ⟨b,miss⟩ := mem_sdiff.mp mem
    by_cases gone : discard J A h e
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp b).1,gone⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,hj,mem_sdiff.mpr ⟨mem_filter.mpr ⟨b,gone⟩,miss⟩⟩)
  exact fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _)

theorem price (j : ℤ) :
    μ j * ((A j).data hh).forest.card + μ j * h * (finals J A hh hT W j).card ≤
      ∑ e ∈ total J A hh hT W j, δ e := by
  let E := total J A hh hT W j
  let D := finals J A hh hT W j
  have sub : D ⊆ E := fun _ he => (mem_inter.mp (final_sub J A hh hT W j he)).2
  have bound : (∑ e ∈ E, (μ j + if e ∈ D then μ j * h else 0)) ≤ ∑ e ∈ E, δ e := by
    refine sum_le_sum fun e he => ?_
    split
    next hi =>
      have p := ((mem_filter.mp (mem_sdiff.mp hi).1).2.2.2).trans (d.adjusted_ge _)
      rw [ceiling,mul_add,mul_one] at p
      exact p
    rw [add_zero]
    have age := (mem_filter.mp (mem_sdiff.mp he).1).2.1
    exact (d.adjusted_window (d.band_eq.mp age).1 (d.band_eq.mp age).2).1
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_comm _ (μ j),mul_comm _ (μ j * h)] at bound
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (count J A hh hT W j)) (Windows.floor_pos d j).le) le_rfl).trans bound

def orderedCost := due J A hh hc hT W - ∑ e ∈ 𝑋, δ e

theorem premium {f : ℤ → ℕ}
    (size : ∀ j, ((A j).data hh).forest.card ≤ (finals J A hh hT W j).card +
      (A j).represented hh + f j) :
    orderedCost J A hh hc hT W + unusedToll J A hh hc hT W ≤
      ∑ j ∈ J, μ j * h * f j := by
  have cost : remainder J A hh hc hT + (∑ i ∈ used J A hh, unitAt L i) ≤
      (∑ j ∈ J, μ j * h * f j) + ∑ j ∈ J, ∑ e ∈ total J A hh hT W j, δ e := by
    rw [remainder,group_units]
    change (∑ j : ↥J, μ j.val * (((((A j).data hh).forest.card -
      (A j).represented hh : ℕ) : ℝ) * (1+h))) + _ ≤ _
    rw [sum_coe_sort J (fun j => μ j * (((((A j).data hh).forest.card -
      (A j).represented hh : ℕ) : ℝ) * (1+h))),←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have p : (A j).represented hh ≤ ((A j).data hh).forest.card := card_image_le
    rw [Nat.cast_sub p]
    have le : (((A j).data hh).forest.card : ℝ) ≤
        ((finals J A hh hT W j).card : ℝ) + (A j).represented hh + f j := by exact_mod_cast size j
    have credit := mul_le_mul_of_nonneg_left le (mul_nonneg (Windows.floor_pos d j).le hh.1.le)
    linarith only [credit,price J A hh hT W j]
  rw [orderedCost,due,extraOmissions]
  linarith only [cost,all_savings J A hh hc hT W]

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.premium

namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "μ" => Windows.floorPrice d
local notation "δ" => Windows.clipped d

/-- The positive part of each omitted label's price gap, grouped by
its actual removal stage. All final labels have zero such gap. -/
def debit (j : ℤ) (i : Fin L.m) :=
  ∑ e ∈ total J A hh hT W j, if L.stage e = i.val + 1 then max 0 (ceiling d j h - δ e) else 0

theorem debit_nonneg (j : ℤ) (i : Fin L.m) : 0 ≤ debit J A hh hT W j i := by
  refine sum_nonneg fun e _ => ?_
  split
  · exact le_max_left _ _
  exact le_rfl

theorem base_and_premium (j : ℤ) :
    ceiling d j h * ((A j).data hh).forest.card ≤
      (∑ e ∈ total J A hh hT W j, δ e) + ∑ i, debit J A hh hT W j i := by
  unfold debit
  rw [sum_comm (s:=univ),←sum_add_distrib]
  have lower := mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α:=ℝ)).mpr (count J A hh hT W j)) (window d j hh).pos.le
  refine lower.trans ?_
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun e he => ?_
  have nn (i : Fin L.m) (_ : i ∈ univ) :
      0 ≤ if L.stage e = i.val+1 then max 0 (ceiling d j h - δ e) else 0 := by
    split
    · exact le_max_left _ _
    exact le_rfl
  rcases L.stage_cases e with zero|⟨i,hi⟩
  · have top := (mem_filter.mp (mem_sdiff.mp he).1).2.2 zero
    exact (top.trans (d.adjusted_ge _)).trans (le_add_of_nonneg_right (sum_nonneg nn))
  have pay := single_le_sum nn (mem_univ i)
  rw [ite_eq_left hi] at pay
  exact sub_le_iff_le_add'.mp ((le_max_right _ _).trans pay)

theorem ordered_debit :
    orderedCost J A hh hc hT W + unusedToll J A hh hc hT W +
      (∑ i ∈ used J A hh, unitAt L i) * h ≤
      ∑ i, ∑ j ∈ J, debit J A hh hT W j i := by
  have bill := sum_le_sum (s:=J) fun j _ => base_and_premium J A hh hT W j
  rw [sum_add_distrib] at bill
  have id : remainder J A hh hc hT + (∑ i ∈ used J A hh, unitAt L i)*(1+h) =
      ∑ j ∈ J, ceiling d j h * ((A j).data hh).forest.card := by
    rw [remainder,group_units]
    change (∑ j : ↥J, μ j.val * (((((A j).data hh).forest.card -
      (A j).represented hh : ℕ) : ℝ) * (1+h))) + _ = _
    rw [sum_coe_sort J (fun j => μ j * (((((A j).data hh).forest.card -
      (A j).represented hh : ℕ) : ℝ) * (1+h))),sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have p : (A j).represented hh ≤ ((A j).data hh).forest.card := card_image_le
    rw [Nat.cast_sub p,ceiling]
    ring
  rw [orderedCost,due,extraOmissions,sum_comm (s:=univ)]
  linarith only [id,bill,all_savings J A hh hc hT W]

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.ordered_debit
