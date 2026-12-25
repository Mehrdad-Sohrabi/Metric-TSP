import Reservations.CloudJointMember
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Integrate the mixed subtour charges over the early interval. The
spoke window starts at its right endpoint, so its original price and
the charge for untouched cuts remain available. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Early PriceIntervals
open Early.Concentration (row in_row active)
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {K : Piece (n+1)} {t : ℝ} {j : ℤ} {J : Finset ℤ} {S : Finset (Fin L.m)}

theorem request_cut (w : Band d j t) (z : Located L j t K)
    (hs : ∀ i ∈ S, (L.site i).level = j ∧ Request L pay i j t K) :
    (∑ i ∈ S, rate L pay i) ≤ Grid.excess x K := by
  choose! U sub rule using fun i hi => (hs i hi).2.2.2
  rw [Grid.excess,ite_eq_right (z.proper w)]
  exact enlarged hx z.nonempty (z.proper w)
    (fun _ hi _ hk => Early.pairwise (hs _ hi).1 (hs _ hk).1)
    (fun _ hi => z.free w (w.active (hs _ hi).1)) sub rule

theorem rate_nn (L : d.Schedules hx) (pay : Fin L.m → ℝ) (i : Fin L.m) :
    0 ≤ rate L pay i :=
  div_nonneg (add_nonneg (Early.funds_nn L i)
    (div_nonneg (ite_nonneg (le_max_left ..) le_rfl) (by norm_num)))
    (mul_nonneg (Windows.floor_pos _ _).le (by norm_num))

theorem rent_paid (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Prices W pay) (w : during d j t) :
    ∃ B O, L.PrefixPieces T t B O ∧
      L.clearPrice t / 2 + (∑ i ∈ row L j, rate L pay i)/2 ≤ prefixRent c x t B O := by
  let A := (row L j).filter fun i => 0 < rate L pay i
  have eq : (∑ i ∈ A, rate L pay i) = ∑ i ∈ row L j, rate L pay i := by
    exact sum_subset (filter_subset _ _) fun i hi no =>
      le_antisymm (not_lt.mp (fun h => no (mem_filter.mpr ⟨hi,h⟩))) (rate_nn ..)
  have lev (i) (hi : i ∈ A) := in_row.mp (mem_filter.mp hi).1
  choose! F hF using fun i (hi : i ∈ A) =>
    request hc hT pr w (lev i hi) (mem_filter.mp hi).2
  have loc : ∀ K ∈ A.image F, Located L j t K := by
    intro K hK
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hK
    exact (hF i hi).1
  refine Persistence.clear_plus hT w.band.pos (prefix_all hT w.band loc) ?_ ?_
  · rw [← eq,← sum_fiberwise_of_maps_to (s:=A) (t:=A.image F) (g:=F)
      (fun i hi => mem_image_of_mem F hi),sum_div]
    refine sum_le_sum fun K hK => ?_
    refine le_trans (div_le_div_of_nonneg_right (request_cut w.band (loc _ hK) ?_)
        (by norm_num)) (rent hT w.band (loc _ hK))
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨lev i h₁,h₂ ▸ hF i h₁⟩
  intro C hC K hK
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hK
  exact (hF i hi).2.1 C hC

def charge (L : d.Schedules hx) (pay : Fin L.m → ℝ) (t : ℝ) :=
  (∑ i ∈ univ.filter (active L t), rate L pay i) / 2

def credit (L : d.Schedules hx) (pay : Fin L.m → ℝ) :=
  ∑ i, Windows.floorPrice d (L.site i).level * 0.0105 * rate L pay i

theorem credit_eq (L : d.Schedules hx) (pay : Fin L.m → ℝ) :
    18.55 * credit L pay = 18.55 * Early.credit L + ∑ i, paidAt L pay i := by
  rw [credit,Early.credit,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have wp : 0 < Windows.floorPrice d (L.site i).level * 0.0105 :=
    mul_pos (Windows.floor_pos _ _) (by norm_num)
  rw [rate,mul_div_cancel₀ _ wp.ne',funds]
  ring

theorem total (pay : Fin L.m → ℝ) {S : Finset ℝ} {w : ℝ → ℝ} (sub : grid L ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * charge L pay t) = credit L pay := by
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
  have E : (∑ t ∈ S, w t * (if active L t i then rate L pay i else 0)) =
      Windows.floorPrice d (L.site i).level * 0.021 * rate L pay i := by
    rw [← eq,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    by_cases yes : active L t i
    · have y : ceiling d (L.site i).level 0.025 < t ∧ t ≤ ceiling d (L.site i).level 0.046 :=
        yes
      rw [ite_eq_left yes,ite_eq_left y]
    have y : ¬(ceiling d (L.site i).level 0.025 < t ∧ t ≤ ceiling d (L.site i).level 0.046) :=
      yes
    rw [ite_eq_right yes,ite_eq_right y,mul_zero,zero_mul]
  rw [E]
  ring

variable (A : ∀ j, Board L j)
  (P : Spokes.Partition (Thresholds.events L J)) (hT : Bands.Greedy L.priorityKey T)

include hT in
theorem joint_pieces (hc : IsMetric c) (pr : Prices W pay) (ht : 0 < t) :
    ∃ B O, L.PrefixPieces T t B O ∧ L.clearPrice t / 2 +
      Thresholds.credit P (liveLosses A) t + charge L pay t ≤ prefixRent c x t B O := by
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
      rw [Early.Concentration.active,hu]
      exact hi
    rw [zero,add_zero,charge,eq]
    exact rent_paid hc hT pr hi
  have zero : univ.filter (active L t) = ∅ :=
    eq_empty_of_forall_notMem fun i hi => hit ⟨i,(mem_filter.mp hi).2⟩
  rw [charge,zero,sum_empty,zero_div,add_zero]
  exact both_credits A P hT ht

include hT in
theorem integral (hc : IsMetric c) (pr : Prices W pay) :
    Thresholds.worth P (liveLosses A) ≤ priceSlack W - L.joint hc - credit L pay := by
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
    (credit := fun t => L.clearPrice t / 2 + Thresholds.credit P (liveLosses A) t + charge L pay t)
    points hw h0 hs (fun t _ ht => joint_pieces A P hT hc pr ht) hT
  simp only [mul_add,sum_add_distrib] at paid
  rw [Thresholds.layer_total P (liveLosses A) sg hs,total (L:=L) pay subset_union_right hs] at paid
  unfold priceSlack
  linarith only [paid,Persistence.cap_bound L hc sub hw h0 hs]


end Reservations.Manuscript.Sparse.Shore
namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Early
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)

include full hT in
theorem focused_tour {pay : Fin L.m → ℝ} (pr : Prices W pay) (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) :
    let g := Grid.metricData hn hc hx unit ht
    TourAt c (3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
      (Grid.floorPrice L hc + (earnings rx W -
        (18.55 * (priceSlack W - L.joint hc - Shore.credit L pay) + Reservations.Directed.childRoom hc L))/2.70)) := by
  intro g
  let A := board L rx full
  have bound := Live.tour_with_price (Discount.levels L rx) A W hc hT (fun _ => highLargeInc L)
    (fun _ i => Discount.weights_sum L i) (fun P => Shore.integral A P hT hc pr) hn unit ht
  have paid : Live.reserve (Discount.levels L rx) A ≤ Reservations.Directed.childRoom hc L :=
    vertices_paid hc rx
  apply bound.mono
  exact sub_le_sub le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (earnings_margin W rx full) (add_le_add le_rfl paid)) (by norm_num)))

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.focused_tour
