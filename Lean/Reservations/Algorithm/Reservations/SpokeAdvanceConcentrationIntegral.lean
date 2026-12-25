import Reservations.SpokeAdvanceConcentrationCut
import Reservations.SpokeAdvanceEarlyTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Preserve the original early credit on single-component sites and
add the proportional payments on sites with split contacts. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early.Concentration
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 450000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

def active (L : d.Schedules hx) (t : ℝ) (i : Fin L.m) :=
  during d (L.site i).level t

def charge (L : d.Schedules hx) (t : ℝ) :=
  (∑ i ∈ univ.filter (active L t), levy L i) / 2

def funds (L : d.Schedules hx) (i : Fin L.m) :=
  Windows.floorPrice d (L.site i).level * 0.0105 * levy L i

def credit (L : d.Schedules hx) := ∑ i, funds L i

theorem funds_nn (L : d.Schedules hx) (i : Fin L.m) : 0 ≤ funds L i :=
  mul_nonneg (mul_nonneg (Windows.floor_pos _ _).le (by norm_num)) (levy_nn L i)

theorem credit_nn (L : d.Schedules hx) : 0 ≤ credit L :=
  sum_nonneg fun _ _ => funds_nn L _

theorem picked (hk : K ∈ group L i) :
    ∃ A ∈ neighbors L i, 0 < (L.site i).load (L.step i) A ∧ part L (base L i) A = K := by
  obtain ⟨A,hA,he⟩ := mem_image.mp hk
  exact ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2,he⟩

theorem split (hi : 2 < usable L i) : Split L i := by
  have hs : ({i} : Finset (Fin L.m)) ⊆ row L (L.site i).level :=
    singleton_subset_iff.mpr (in_row.mpr rfl)
  obtain ⟨f,g,r,_,p⟩ := distinct hs (by intro u hu; rw [mem_singleton.mp hu]; exact hi)
  obtain ⟨hf,hg,ord⟩ := p i (mem_singleton_self _)
  obtain ⟨A,hA,ha,eA⟩ := picked hf
  obtain ⟨B,hB,hb,eB⟩ := picked hg
  exact ⟨A,hA,ha,B,hB,hb,fun h =>
    (lt_irrefl _) (ord i (mem_singleton_self _) (eB.symm.trans (h.symm.trans eA)))⟩

theorem stronger (L : d.Schedules hx) (i : Fin L.m) :
    Early.funds L i ≤ funds L i := by
  rw [Early.funds]
  split
  next h =>
    have h₁ : usable L i ≤ 2 := not_lt.mp fun hu => apart (split hu) h
    have h₂ : mass L i - 2 ≤ levy L i := sub_le_sub_left h₁ _
    exact mul_le_mul_of_nonneg_left (max_le (levy_nn L i) h₂)
      (mul_nonneg (Windows.floor_pos _ _).le (by norm_num))
  exact funds_nn L i

theorem total {S : Finset ℝ} {w : ℝ → ℝ} (sub : grid L ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * charge L t) = credit L := by
  simp only [charge,credit,sum_filter,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hl : ceiling d (L.site i).level 0.025 ∈ grid L :=
    mem_union_left _ (mem_image_of_mem (base L) (mem_univ i))
  have hr : ceiling d (L.site i).level 0.046 ∈ grid L :=
    mem_union_right _ (mem_image_of_mem (fun i => ceiling d (L.site i).level 0.046) (mem_univ i))
  have le : ceiling d (L.site i).level 0.025 ≤ ceiling d (L.site i).level 0.046 :=
    mul_le_mul_of_nonneg_left (by norm_num) (Windows.floor_pos _ _).le
  have eq := (d.layer_interval hs (sub hl) (sub hr) le).trans (width_eq _ _)
  have E : (∑ t ∈ S, w t * (if active L t i then levy L i else 0)) =
      Windows.floorPrice d (L.site i).level * 0.021 * levy L i := by
    rw [← eq,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    by_cases yes : active L t i
    · have y : ceiling d (L.site i).level 0.025 < t ∧ t ≤ ceiling d (L.site i).level 0.046 :=
        yes
      rw [ite_eq_left yes,ite_eq_left y]
    have y : ¬(ceiling d (L.site i).level 0.025 < t ∧ t ≤ ceiling d (L.site i).level 0.046) :=
      yes
    rw [ite_eq_right yes,ite_eq_right y,mul_zero,zero_mul]
  rw [E,funds]
  ring

variable [NeZero n] (A : ∀ j, Board L j)
  (P : Spokes.Partition (Thresholds.events L J)) (hT : Bands.Greedy L.priorityKey T)

include hT in
theorem joint_pieces (ht : 0 < t) :
    ∃ B O, L.PrefixPieces T t B O ∧ L.clearPrice t / 2 +
      Thresholds.credit P (liveLosses A) t + charge L t ≤ prefixRent c x t B O := by
  by_cases hit : ∃ i, active L t i
  · obtain ⟨i,hi⟩ := hit
    have zero : Thresholds.credit P (liveLosses A) t = 0 := sum_eq_zero fun z hz =>
      ite_eq_right fun q => Early.disjoint P (mem_product.mp hz).2 q hi
    have eq : univ.filter (active L t) = row L (L.site i).level := by
      ext u
      rw [in_row,mem_filter]
      constructor
      · intro hu
        exact one_level (during.band hu.2) (during.band hi)
      intro hu
      refine ⟨mem_univ _,?_⟩
      rw [active,hu]
      exact hi
    rw [zero,add_zero,charge,eq]
    exact rent_paid hT hi
  have zero : univ.filter (active L t) = ∅ :=
    eq_empty_of_forall_notMem fun i hi => hit ⟨i,(mem_filter.mp hi).2⟩
  rw [charge,zero,sum_empty,zero_div,add_zero]
  exact both_credits A P hT ht

include hT in
theorem integral (W : Realized L T) (hc : IsMetric c) :
    Thresholds.worth P (liveLosses A) ≤ priceSlack W - L.joint hc - credit L := by
  let S := (Thresholds.grid P ∪ L.complete hc) ∪ grid L
  have nns : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact (mem_union.mp h).elim (Thresholds.grid_nn P hc t) (L.complete_nn hc t)
    exact grid_nn L t h
  have sub : L.complete hc ⊆ S := subset_union_right.trans subset_union_left
  have points : L.points ⊆ S := subset_union_left.trans sub
  have sg : Thresholds.grid P ⊆ S := subset_union_left.trans subset_union_left
  obtain ⟨w,hw,h0,hs⟩ := d.weights S nns
  have paid := W.integrated_pieces
    (credit := fun t => L.clearPrice t / 2 + Thresholds.credit P (liveLosses A) t + charge L t)
    points hw h0 hs (fun t _ ht => joint_pieces A P hT ht) hT
  simp only [mul_add,sum_add_distrib] at paid
  rw [Thresholds.layer_total P (liveLosses A) sg hs,total (L:=L) subset_union_right hs] at paid
  unfold priceSlack
  linarith only [paid,Persistence.cap_bound L hc sub hw h0 hs]

end Reservations.Assembly.Discount.Cutoff.Early.Concentration

namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Early
set_option maxHeartbeats 620000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)

include full hT in
theorem concentration_tour (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) :
    let g := Grid.metricData hn hc hx unit ht
    TourAt c (3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
      (Grid.floorPrice L hc + (earnings rx W -
        (18.55 * (priceSlack W - L.joint hc - Concentration.credit L) + Reservations.Directed.childRoom hc L))/2.70)) := by
  intro g
  let A := board L rx full
  have bound := Live.tour_with_price (levels L rx) A W hc hT (fun _ => highLargeInc L)
    (fun _ i => weights_sum L i) (fun P => Concentration.integral A P hT W hc) hn unit ht
  have paid : Live.reserve (levels L rx) A ≤ Reservations.Directed.childRoom hc L :=
    vertices_paid hc rx
  apply bound.mono
  exact sub_le_sub le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (earnings_margin W rx full) (add_le_add le_rfl paid)) (by norm_num)))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.concentration_tour
