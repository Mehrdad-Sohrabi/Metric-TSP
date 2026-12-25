import Reservations.PathPressureFunded
import Reservations.PathPaperIncidence

/-!
# Extra incidence allowance on blocks without surviving cycles
At a child in two or more complex blocks the articulation allowance
covers all occurrences. At a child in a single such block, the base
excess price is free whenever that block is acyclic in its heavy pool.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U : Piece n}

def bridgeCreditAt (J : Finset (Piece n)) :=
  if q.relevant J ∧ q.cycles J = 0 then ∑ U ∈ J, unitVa x U else 0

def bridgeAt (U : Piece n) := q.cyclic.filter fun J =>
  (q.relevant J ∧ q.cycles J = 0) ∧ U ∈ J

theorem unitVa_nn_at (hx : x ∈ subtourLP n) (hu : U ∈ q.final) : 0 ≤ unitVa x U := by
  exact le_min (by norm_num [Paths.Price.eps]) (div_nonneg
    (mul_nonneg (by norm_num [Paths.Price.eps,Column.f])
      (R.child_excess hx (q.final_sub hu))) (by norm_num))

theorem unitVa_base (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    unitVa x U ≤ (Paths.Price.w₀:ℝ)*(cutSum x U - 2) := by
  have hn : (Paths.Price.eps:ℝ)/Column.f/2 ≤ Paths.Price.w₀ :=
    by norm_num [Paths.Price.eps,Column.f,Paths.Price.w₀,Column.k,Column.ded]
  refine le_trans (min_le_right _ _) ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hn (R.child_excess hx (q.final_sub hu))

theorem bridgeCreditAt_nn (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    0 ≤ q.bridgeCreditAt J :=
  ite_nonneg (sum_nonneg fun _ hu => q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp hj).1 hu)) le_rfl

theorem bridgeAt_sub (U) : q.bridgeAt U ⊆ q.complexAt U := by
  intro J hj
  obtain ⟨hj,⟨hr,_⟩,hu⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨q.member_iff.mpr ⟨(mem_filter.mp hj).1,hu⟩,hj,hr.2.2⟩

theorem bridgeAt_sum :
    (∑ J ∈ q.cyclic, q.bridgeCreditAt J) =
    ∑ U ∈ q.final, ((q.bridgeAt U).card:ℝ) * unitVa x U := by
  have h (J) (hj : J ∈ q.cyclic) : q.bridgeCreditAt J =
      ∑ U ∈ q.final, if ((q.relevant J ∧ q.cycles J = 0) ∧ U ∈ J)
        then unitVa x U else 0 := by
    rw [bridgeCreditAt]
    split
    next hh =>
      simp only [hh,true_and,← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr (q.blocks.sub _ (mem_filter.mp hj).1)]
    next hh => simp only [hh,false_and,ite_false,sum_const_zero]
  rw [sum_congr rfl h,sum_comm]
  exact sum_congr rfl fun U _ => by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

theorem no_circuit (hj : q.relevant J) (hz : q.cycles J = 0) : (q.circuit J).pool = ∅ := by
  obtain ⟨H,hh⟩ := q.basis J
  have hc := q.cycles_eq hj hh
  rw [hz,zero_add] at hc
  have eq := eq_of_subset_of_card_le hh.sub hc.ge
  have ha := hh.acyclic
  rw [eq] at ha
  have hs := isAcyclic_of_subset (q.circuit J).sub ha
  refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hn : i ≠ j := fun h => (q.mem_F.mp ((q.circuit J).in_region he)).ne (congrArg q.U h)
    exact (q.circuit J).solid _ he
      (isAcyclic_iff_forall_adj_isBridge.mp hs (edgeGraph_adj.mpr ⟨he,hn⟩))

theorem bridge_separate (hu : U ∈ q.patchSupport q.cyclic)
    (hm : (q.complexAt U).card ≤ 1) : q.bridgeAt U = ∅ := by
  obtain ⟨J,hj,hU⟩ := mem_biUnion.mp hu
  obtain ⟨hU,V,i,j,_,_,he⟩ := mem_filter.mp hU
  have hp := (edgeGraph_adj.mp he).1
  have hr := (q.circuit J).nonempty ⟨_,hp⟩
  have hk : J ∈ q.complexAt U :=
    mem_filter.mpr ⟨q.member_iff.mpr ⟨(mem_filter.mp hj).1,hU⟩,hj,hr.2.2⟩
  refine eq_empty_iff_forall_notMem.mpr fun K hK => ?_
  obtain rfl := card_le_one.mp hm _ hk _ (q.bridgeAt_sub U hK)
  exact notMem_empty _ (q.no_circuit hr (mem_filter.mp hK).2.1.2 ▸ hp)

theorem bridge_unit (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    ((q.bridgeAt U).card:ℝ)*unitVa x U +
      (Paths.Price.w₀:ℝ)*(if U ∈ q.patchSupport q.cyclic then cutSum x U-2 else 0) ≤
    q.drawVa U + (Paths.Price.w₀:ℝ)*(cutSum x U-2) := by
  have hn := q.unitVa_nn_at hx hu
  have he := R.child_excess hx (q.final_sub hu)
  by_cases h : 2 ≤ (q.complexAt U).card
  · rw [drawVa,ite_eq_left h]
    refine add_le_add (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (q.bridgeAt_sub U))) hn)
      (mul_le_mul_of_nonneg_left ?_ weight_limits.1)
    split
    · exact le_rfl
    exact he
  · rw [drawVa,ite_eq_right h]
    have hm : (q.complexAt U).card ≤ 1 := by omega
    split
    next hp => rw [q.bridge_separate hp hm,card_empty,Nat.cast_zero,zero_mul]
    rw [mul_zero,add_zero,zero_add]
    refine le_trans ?_ (q.unitVa_base hx hu)
    exact mul_le_of_le_one_left hn (by exact_mod_cast (card_le_card (q.bridgeAt_sub U)).trans hm)

theorem bridge_base (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.cyclic, q.bridgeCreditAt J) +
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
  have hb := sum_le_sum (s:=q.final) fun U hu => q.bridge_unit hx hu
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (q.patch_vertices _ Subset.rfl),sum_add_distrib,← mul_sum] at hb
  rw [hm,q.bridgeAt_sum,localVa]
  have hle : (∑ J ∈ D, q.netPressure J) ≤
      (∑ U ∈ q.patchSupport q.cyclic, (cutSum x U-2)) + topExtra R := by linarith only [hh,he,hn]
  linarith only [hb,mul_le_mul_of_nonneg_left hle weight_limits.1]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.bridge_base
