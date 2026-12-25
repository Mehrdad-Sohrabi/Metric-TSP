import Reservations.SpokeAdvanceEarlyMass
import Reservations.SpokePayments

/-! For each side of a principal pair, the balance pays for the entire
family of contacts not reached at the early threshold. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 300000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

def outside (L : d.Schedules hx) (i : Fin L.m) :=
  (L.localPlan (L.site i)).final.filter fun V => ¬Near L i V

def edgePool (L : d.Schedules hx) (i : Fin L.m) (U : Piece n) :=
  (outside L i).biUnion (L.contactEdges i U)

theorem pool_mass (hu : U ∈ (L.step i).ends) :
    ∑ e ∈ edgePool L i U, x e = ∑ V ∈ outside L i, (L.site i).link U V := by
  have hs : outside L i ⊆ (L.step i).rest :=
    (filter_subset _ _).trans ((L.localPlan _).after _ (L.in_plan i))
  have dis : (outside L i : Set (Piece n)).PairwiseDisjoint (L.contactEdges i U) :=
    fun _ hv _ hw h => contact_apart hu (hs hv) (hs hw) h
  rw [edgePool,sum_biUnion dis]
  exact sum_congr rfl (fun V hv => contact_mass hu (hs hv))

theorem pool_credit (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hp : L.Principal i) (hu : U ∈ (L.step i).ends)
    (hh : 0.025 ≤ W.pairPrice i) (hb : W.balance i < L.price i * 0.025) :
    L.price i * 0.025 * (∑ V ∈ outside L i, (L.site i).link U V) ≤ W.balance i := by
  have sub : outside L i ⊆ (L.step i).rest :=
    (filter_subset _ _).trans ((L.localPlan _).after _ (L.in_plan i))
  have hout : edgePool L i U ⊆ betweenEdges U (L.C i) := by
    intro e he
    obtain ⟨A,hA,he⟩ := mem_biUnion.mp he
    exact principal_bills hp hu (contact_billed hu (sub hA) he)
  rw [← pool_mass hu]
  rcases (edgePool L i U).eq_empty_or_nonempty with emp|ne
  · rw [emp,sum_empty,mul_zero]
    exact W.balance_nonneg hc hT i
  obtain ⟨e,he,hle⟩ := exists_min_image _ c ne
  obtain ⟨A,hA,hcut⟩ := mem_biUnion.mp he
  have hup := (mem_filter.mp (mem_inter.mp hcut).2).2
  have hcell := ((L.site i).mem_children.mp
    ((L.avail i).sub (Bands.Region.Step.ends_sub (L.avail i) hu))).1
  have hlow : L.price i ≤ c e :=
    hcell.price (end_separate hu (sub hA)).2 (mem_inter.mp hcut).1
  have h := W.principal_credit hT (L.layers hc) hp hu hout he hle hup
  rw [W.margin_eq] at h
  have ha : 0.025 ≤ Bands.surcharge (L.price i) (c e) := by
    by_contra! le
    have he' : c e ≤ base L i := by
      apply (d.adjusted_ge _).trans
      rw [d.adjusted_edge (i:=(L.site i).level) hlow hup]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl le.le) (Windows.floor_pos _ _).le
    obtain ⟨v,hv,u,hu',eq⟩ := (mem_filter.mp (mem_inter.mp hcut).1).2
    have hv' : v ∈ Both L i := by
      change U ∈ insert (L.U i) {L.V i} at hu
      rcases mem_insert.mp hu with rfl|hs
      · exact mem_union_left _ hv
      rw [mem_singleton.mp hs] at hv
      exact mem_union_right _ hv
    refine (mem_filter.mp hA).2 ⟨u,hu',v,hv',?_,?_⟩
    · exact fun e => disjoint_left.mp (end_separate hu (sub hA)).2 hv (e ▸ hu')
    rw [Sym2.eq_swap,← eq]
    exact he'
  have hlo : L.price i * 0.025 ≤ L.adjustedUnit i *
      min (W.pairPrice i) (Bands.surcharge (L.price i) (c e)) :=
    mul_le_mul (Windows.floor_ge _ _) (le_min hh ha) (by norm_num) (L.adjustedUnit_pos i).le
  have hc' := (mul_le_mul_of_nonneg_right hlo
    (le_min zero_le_one (sum_nonneg fun e _ => hx.1 e))).trans h
  rcases le_total 1 (∑ e ∈ edgePool L i U, x e) with h₁|h₂
  · rw [min_eq_left h₁,mul_one] at hc'
    exact (hb.not_ge hc').elim
  rwa [min_eq_right h₂] at hc'

theorem pool_gap (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hp : L.Principal i) (hh : 0.025 ≤ W.pairPrice i)
    (hb : W.balance i < L.price i * 0.025) :
    L.price i * 0.025 * (2 * (Column.f:ℝ) - (L.localPlan (L.site i)).deficit (L.step i)) ≤
      L.price i * 0.025 * (mass L i - 2) + 2 * W.balance i := by
  have hu : (L.step i).U ∈ (L.step i).ends := mem_insert_self ..
  have hv : (L.step i).V ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have sum : mass L i + ∑ V ∈ outside L i, (L.site i).load (L.step i) V =
      (L.localPlan (L.site i)).finalMass (L.step i) :=
    sum_filter_add_sum_filter_not _ _ _
  unfold Bands.Region.load at sum
  rw [sum_add_distrib] at sum
  have h₁ := gap_le L i
  rw [← sum] at h₁
  have hl : 0 ≤ L.price i * 0.025 := mul_nonneg (d.positive _).le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h₁ hl,
    pool_credit W hc hT hp hu hh hb,pool_credit W hc hT hp hv hh hb]

end Reservations.Assembly.Discount.Cutoff.Early
