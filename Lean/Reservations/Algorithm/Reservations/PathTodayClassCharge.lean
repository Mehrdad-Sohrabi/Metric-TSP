import Reservations.PathTodayClassDebit

/-!
# §6.7. Incidences outside the two-terminal components

The exchanged forest charges only ends of intact strings in
components with at least three terminals. Every such string is counted
at most twice, independently of its length.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T} {C : q.CycleSet J}

def largeRims (q : Schedule R R.children) (H : Labels q.final.card) (J) :=
  (q.largeStrings H J).biUnion (q.rimLinks J)

theorem largeRims_bound (hj : q.relevant J) (H : Labels q.final.card) :
    (q.largeRims H J).card ≤ 2*(q.largeStrings H J).card := by
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s:=q.largeStrings H J) fun A ha =>
    q.rim_count hj (q.unbroken_mem.mp (mem_filter.mp ha).1).1
  simpa only [sum_const,smul_eq_mul,mul_comm] using h

namespace HeavyDirections

def largeEnds (E : q.HeavyDirections J F T) (H : Labels q.final.card) (U : Piece n) :=
  (E.held U).filter fun V => (q.indexed (q.largeRims H J)).Adj U V

theorem largeEnds_count (E : q.HeavyDirections J F T) (hf : F ⊆ q.heavyPool J)
    (hj : q.relevant J) (H : Labels q.final.card) :
    (∑ U ∈ J ∩ q.ordinary, ((E.largeEnds H U).card:ℝ)) ≤ 2*((q.largeStrings H J).card:ℝ) := by
  have h := E.sum_held (fun U V => if (q.indexed (q.largeRims H J)).Adj U V
    then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  unfold largeEnds
  rw [h]
  refine le_trans ?_ (show ((q.largeRims H J).card:ℝ) ≤ 2*((q.largeStrings H J).card:ℝ) by
    exact_mod_cast largeRims_bound hj H)
  refine Nat.cast_le.mpr (card_le_card (fun e he => ?_))
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact (E.held_index hf he _).mp h

theorem Shift.charged_large (g : D.Shift E) (hx : x ∈ subtourLP n)
    (hj : q.relevant J) (h : q.First H J) (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (ht : 3 ≤ (q.terminals J).card) (hu : U ∈ C.interior) (h₀ : 0 < E.spent U)
    (hn : q.neighbors U ≠ usable R.graph J U) :
    E.sharedEnds H U ⊆ E.largeEnds H U := by
  intro V hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  have hr := (q.indexed_union ha).resolve_right
    (C.no_inner_adj hj.1 h.1 t hk hu (E.held_sub U hv))
  obtain ⟨i,j,rfl,rfl,he⟩ := hr
  obtain ⟨A,hA,hr⟩ := mem_biUnion.mp (edgeGraph_adj.mp he).1
  have hi : q.U i ∈ A := by
    obtain ⟨hp,k,hk,hk'⟩ := mem_filter.mp (mem_sdiff.mp hr).1
    rcases Sym2.mem_iff.mp hk with rfl|rfl
    · exact hk'
    exfalso
    apply (mem_sdiff.mp hr).2
    refine mem_filter.mpr ⟨hp,fun k hmem => ?_⟩
    rcases Sym2.mem_iff.mp hmem with rfl|rfl
    · exact (mem_inter.mp hu).2
    exact (mem_inter.mp (component_sub (q.unbroken_mem.mp hA).1 hk')).2
  have hal : A ∈ q.largeStrings H J := by
    refine mem_filter.mpr ⟨hA,?_⟩
    rintro ⟨K,hK,hs⟩
    exact hn (g.pair_site hx hj h t hk ht hu h₀ hA hi hK hs)
  exact mem_filter.mpr ⟨hv,q.indexed_adj.mpr (edgeGraph_adj.mpr
    ⟨mem_biUnion.mpr ⟨A,hal,hr⟩,he.ne⟩)⟩

theorem Shift.charge_large_end (g : D.Shift E) {w r : ℝ} (hw : IncidenceRate w r)
    (C : q.CycleSet J) (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (ht : 3 ≤ (q.terminals J).card)
    (hu : U ∈ C.interior) :
    w*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤ qE*q.loss U +
      (q.loss U - E.charged U) + r*((E.largeEnds H U).card:ℝ) := by
  obtain ⟨hj',ho⟩ := mem_inter.mp (C.in_subset hu)
  have hn := q.loss_nn hx (q.ordinary_final ho)
  by_cases hp : 0 < E.charged U
  · unfold charged at hp ⊢
    split at hp
    next => exact (lt_irrefl _ hp).elim
    next hch =>
      rw [ite_eq_right hch]
      exact (g.charge_end hw C hx hj h t hk (C.in_subset hu)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card (g.charged_large hx hj h t hk ht hu hp hch))) hw.rate_nn))
  have hb := (card_le_card (C.contactEnds_sub hj.1 U)).trans_eq
    (q.ordinary_degree (mem_filter.mp hj.1).1 hj' ho)
  have h₂ : w * (((C.contactEnds U).card:ℝ)*q.loss U) ≤ w * (2*q.loss U) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hn)
      hw.weight_nn
  linarith only [h₂,mul_le_mul_of_nonneg_right hw.free hn,not_lt.mp hp,
    mul_nonneg hw.rate_nn (Nat.cast_nonneg (α:=ℝ) (E.largeEnds H U).card)]

theorem Shift.charge_large (g : D.Shift E) {w r : ℝ} (hw : IncidenceRate w r)
    (C : q.CycleSet J) (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (ht : 3 ≤ (q.terminals J).card) :
    w*(C.insideLoss + C.interiorFee) ≤ qE*q.hardLoss J +
      (q.hardLoss J - E.chargedTotal) + r*(2*((q.largeStrings H J).card:ℝ)) := by
  have h₀ := sum_le_sum (s:=C.interior) fun U hu =>
    g.charge_large_end hw C hx hj h t hk ht hu
  have h₁ : (∑ U ∈ C.interior, ((E.largeEnds H U).card:ℝ)) ≤
      2*((q.largeStrings H J).card:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg C.in_subset (fun _ _ _ => Nat.cast_nonneg _)).trans
      (E.largeEnds_count g.basis.sub hj H)
  have h₂ : qE*C.insideLoss ≤ qE*q.hardLoss J := by
    rw [q.hard_eq hj]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))) qe_nonneg
  have h₃ : (∑ U ∈ C.interior, (q.loss U - E.charged U)) ≤ q.hardLoss J - E.chargedTotal := by
    rw [q.hard_eq hj,blockLosses,chargedTotal,← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => sub_nonneg.mpr (E.charged_le_loss hx hj.1 hu))
  simp only [sum_add_distrib,← mul_sum,C.interior_fee_sum] at h₀
  unfold CycleSet.insideLoss at h₂ ⊢
  linarith only [h₀,h₂,h₃,mul_le_mul_of_nonneg_left h₁ hw.rate_nn]

end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.charge_large
