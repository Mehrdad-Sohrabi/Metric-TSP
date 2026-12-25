import Reservations.PathBridgeShare

/-!
# Funding every vertex outside the cycle support

A block of positive heavy cycle rank can contain bridge strings.
At each vertex absent from its cycle support retain the same credit
as on an acyclic block. A vertex of several complex blocks uses
the articulation account. In a unique complex block its base excess
is still available since the cycle charge does not use this vertex.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U : Piece n}


def offCycle (J : Finset (Piece n)) := J \ q.vertices (q.circuit J).pool J

def offCycleCredit (J : Finset (Piece n)) :=
  if q.relevant J then ∑ U ∈ q.offCycle J, unitVa x U else 0

def offCycleAt (U : Piece n) := q.cyclic.filter fun J =>
  q.relevant J ∧ U ∈ q.offCycle J

theorem offCycle_of_zero (hj : q.relevant J) (hz : q.cycles J = 0) :
    q.offCycle J = J := by
  have he : q.vertices (q.circuit J).pool J = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun U hu => ?_
    obtain ⟨_,_,_,_,_,_,ha⟩ := mem_filter.mp hu
    exact notMem_empty _ (q.no_circuit hj hz ▸ (edgeGraph_adj.mp ha).1)
  rw [offCycle,he,sdiff_empty]

theorem offCycleCredit_zero (hz : q.cycles J = 0) :
    q.offCycleCredit J = q.bridgeCreditAt J := by
  by_cases h : q.relevant J
  · rw [offCycleCredit,ite_eq_left h,q.offCycle_of_zero h hz,bridgeCreditAt,
      ite_eq_left (And.intro h hz)]
  rw [offCycleCredit,ite_eq_right h,bridgeCreditAt,ite_eq_right (fun hn => h hn.1)]

def offCycleExtra (J) := q.offCycleCredit J - q.bridgeCreditAt J

theorem offCycleExtra_nn (hx : x ∈ subtourLP n) (J) : 0 ≤ q.offCycleExtra J := by
  rw [offCycleExtra,sub_nonneg]
  by_cases z : q.cycles J = 0
  · rw [q.offCycleCredit_zero z]
  rw [bridgeCreditAt,ite_eq_right (fun h => z h.2),offCycleCredit]
  split
  next hj =>
    exact sum_nonneg fun _ hu =>
      q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp hj.1).1 (mem_sdiff.mp hu).1)
  exact le_rfl

theorem offCycleAt_sub (U) : q.offCycleAt U ⊆ q.complexAt U := by
  intro J hj
  obtain ⟨hj,hr,hu⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨q.member_iff.mpr ⟨(mem_filter.mp hj).1,(mem_sdiff.mp hu).1⟩,hj,hr.2.2⟩

theorem offCycleAt_sum :
    (∑ J ∈ q.cyclic, q.offCycleCredit J) =
    ∑ U ∈ q.final, ((q.offCycleAt U).card:ℝ) * unitVa x U := by
  have h (J) (hj : J ∈ q.cyclic) : q.offCycleCredit J =
      ∑ U ∈ q.final, if q.relevant J ∧ U ∈ q.offCycle J then unitVa x U else 0 := by
    have sub : q.offCycle J ⊆ q.final := sdiff_subset.trans (q.blocks.sub _ (mem_filter.mp hj).1)
    rw [offCycleCredit]
    split
    next hh => simp only [hh,true_and,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    next hh => simp only [hh,false_and,ite_false,sum_const_zero]
  rw [sum_congr rfl h,sum_comm]
  exact sum_congr rfl fun U _ => by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

theorem offCycle_separate (hu : U ∈ q.patchSupport q.cyclic)
    (hm : (q.complexAt U).card ≤ 1) : q.offCycleAt U = ∅ := by
  obtain ⟨J,hj,hU⟩ := mem_biUnion.mp hu
  obtain ⟨hJ,V,i,j,_,_,he⟩ := mem_filter.mp hU
  have hp := (edgeGraph_adj.mp he).1
  have hr := (q.circuit J).nonempty ⟨_,hp⟩
  have hk : J ∈ q.complexAt U :=
    mem_filter.mpr ⟨q.member_iff.mpr ⟨(mem_filter.mp hj).1,hJ⟩,hj,hr.2.2⟩
  refine eq_empty_iff_forall_notMem.mpr fun K hK => ?_
  obtain rfl := card_le_one.mp hm _ hk _ (q.offCycleAt_sub U hK)
  exact (mem_sdiff.mp (mem_filter.mp hK).2.2).2 hU

theorem offCycle_unit (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    ((q.offCycleAt U).card:ℝ)*unitVa x U +
      (Paths.Price.w₀:ℝ)*(if U ∈ q.patchSupport q.cyclic then cutSum x U-2 else 0) ≤
    q.drawVa U + (Paths.Price.w₀:ℝ)*(cutSum x U-2) := by
  have hn := q.unitVa_nn_at hx hu
  have he := R.child_excess hx (q.final_sub hu)
  by_cases h : 2 ≤ (q.complexAt U).card
  · rw [drawVa,ite_eq_left h]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (q.offCycleAt_sub U))) hn)
      (mul_le_mul_of_nonneg_left ?_ weight_limits.1)
    split
    · exact le_rfl
    exact he
  · rw [drawVa,ite_eq_right h]
    have hm : (q.complexAt U).card ≤ 1 := by omega
    split
    next hp => rw [q.offCycle_separate hp hm,card_empty,Nat.cast_zero,zero_mul]
    rw [mul_zero,add_zero,zero_add]
    refine le_trans ?_ (q.unitVa_base hx hu)
    exact mul_le_of_le_one_left hn (by exact_mod_cast (card_le_card (q.offCycleAt_sub U)).trans hm)

theorem offCycle_base (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, q.offCycleCredit J) +
      (Paths.Price.w₀:ℝ)*(∑ J ∈ q.cyclic, max (q.netPressure J) 0) ≤
      q.localVa + (Paths.Price.w₀:ℝ)*((∑ U ∈ q.final, (cutSum x U - 2)) + topExtra R) := by
  let D := q.cyclic.filter fun J => 0 ≤ q.netPressure J
  have sub : D ⊆ q.cyclic := filter_subset _ _
  have hh := q.patch_bound D hx sub
  have hs : q.patchSupport D ⊆ q.patchSupport q.cyclic := by
    intro U hu
    obtain ⟨J,hj,h⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨J,sub hj,h⟩
  have he := sum_le_sum_of_subset_of_nonneg hs (f:=fun U => cutSum x U - 2)
    (fun U hu _ => R.child_excess hx (q.final_sub (q.patch_vertices _ Subset.rfl hu)))
  have hn : 0 ≤ ∑ J ∈ D, (q.circuit J).surplus :=
    sum_nonneg fun J _ => (q.circuit J).surplus_nn hx
  have hm : (∑ J ∈ q.cyclic, max (q.netPressure J) 0) = ∑ J ∈ D, q.netPressure J := by
    unfold D
    rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    split
    next h => exact max_eq_left h
    next h => exact max_eq_right (le_of_not_ge h)
  have hb := sum_le_sum (s:=q.final) fun U hu => q.offCycle_unit hx hu
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (q.patch_vertices _ Subset.rfl),sum_add_distrib,← mul_sum] at hb
  rw [hm,q.offCycleAt_sum,localVa]
  have hle : (∑ J ∈ D, q.netPressure J) ≤
      (∑ U ∈ q.patchSupport q.cyclic, (cutSum x U-2)) + topExtra R := by linarith only [hh,he,hn]
  linarith only [hb,mul_le_mul_of_nonneg_left hle weight_limits.1]

theorem offCycle_funded (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, (q.pressureCredit J + q.offCycleCredit J)) + (∑ U ∈ q.final, smallFee (cutSum x U-2)) ≤
    (∑ U ∈ q.final, excessFee (cutSum x U-2)) +
      wi*((∑ U ∈ q.final, q.heavyInc U) + topExtra R) + q.localVa := by
  have hh := sum_le_sum (s:=q.cyclic) fun J _ => q.credit_layers J
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  have he : (∑ J ∈ q.cyclic, q.overcharge J) ≤ ∑ U ∈ q.final, q.heavyInc U := by
    rw [← q.extra_total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ =>
      sum_nonneg fun _ _ => q.extra_nn _
  obtain ⟨h₀,h₁,h₂⟩ := weight_limits
  have h₃ : 0 ≤ wi := h₀.trans h₁
  have h₄ := q.offCycle_base hx
  have h₅ := q.positive_layer hx h₂
  have hf : ∀ U, excessFee (cutSum x U-2) =
      (Paths.Price.w₀:ℝ)*(cutSum x U-2) +
      (wi-Paths.Price.w₀)*max (cutSum x U-2-Column.cT) 0 + smallFee (cutSum x U-2) :=
    fun _ => rfl
  simp only [hf,sum_add_distrib,← mul_sum]
  unfold endFee at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he h₃,h₄,
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr h₁)]


end Reservations.Bands.Region.Schedule

#print axioms Reservations.Bands.Region.Schedule.offCycle_funded
