import Reservations.CloudJointCore
import Reservations.CloudJointMatching
import Reservations.SpokeAdvanceSplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every unpaid row has a quantitative mass bound. The only ways a
split can survive the comparison are a lower removal in the same
region, or a later separating removal in its own schedule. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Grid Bands.Schedules
open Discount.Cutoff Spokes Matching Route Bands.Residual
set_option maxHeartbeats 1800000
set_option maxRecDepth 10800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {S A : Finset (Fin L.m)} {j : ℤ}

theorem excess (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (pos : boost L i < pay i) :
    5 * (pay i - boost L i) < L.price i * (Early.Concentration.usable L i - 2.01) := by
  have profitable := (boost_nn L i).trans_lt pos
  have pr := P.tight i profitable
  obtain ⟨_,principal,far,split,high,small⟩ := P.pending i profitable
  have hn := sitePrice_nonneg L i
  have bound := (L.localPlan _).bounded hx (L.in_plan i)
  have pool := Early.pool_gap W hc hT principal ((by norm_num : (0.025:ℝ) ≤ 0.05).trans high)
    (small.trans_le (mul_le_mul_of_nonneg_left (by norm_num) hn))
  have fee : 18.55 * (L.price i * 0.0105 * Early.Concentration.levy L i) ≤ boost L i := by
    rw [boost,Early.funds,ite_eq_right (Early.apart split),sub_zero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Windows.floor_ge _ _) (by norm_num))
      (Early.Concentration.levy_nn L i)) (by norm_num)
  exact expansion hn (mul_le_mul_of_nonneg_left
      (show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]) hn)
    (mul_nonneg hn (bound.1.trans bound.2)) (W.balance_nonneg hc hT i) pool fee
    (pr.2.trans (sub_le_sub (mul_le_mul_of_nonneg_left (far_remainder far) hn) le_rfl)) pos

theorem available (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (pos : boost L i < pay i) :
    2.01 < Early.Concentration.usable L i := by
  by_contra! low
  exact ((mul_pos (by norm_num) (sub_pos.mpr pos)).trans (excess hc hT P pos)).not_ge
    (mul_nonpos_of_nonneg_of_nonpos (sitePrice_nonneg L i) (sub_nonpos.mpr low))

section Row
open Early.Concentration

/-- The strict Hall inequality comes with a price for the unused
components. This estimate holds on every subset of a single level. -/
theorem row_bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (hs : S ⊆ row L j) (ne : S.Nonempty)
    (pos : ∀ i ∈ S, boost L i < pay i) :
    5 * (∑ i ∈ S, (pay i - boost L i)) <
      d.s j * (2 * ((S.biUnion (group L)).card:ℝ) - 2.01 * (S.card:ℝ)) := by
  have h : ∑ i ∈ S, usable L i ≤ ∑ _K ∈ S.biUnion (group L), (2:ℝ) := by
    calc
      _ ≤ ∑ i ∈ S, ∑ K ∈ S.biUnion (group L), share L i K :=
        sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
          (subset_biUnion_of_mem _ hi) fun _ _ _ => share_nn L i _
      _ = ∑ K ∈ S.biUnion (group L), ∑ i ∈ S, share L i K := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun K _ => ?_
        exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => share_nn L _ K).trans
          ((share_total L j K).trans_le (min_le_right _ _))
  have h' := sum_lt_sum_of_nonempty ne (fun i hi => show
      5 * (pay i - boost L i) < d.s j * (usable L i - 2.01) by
    rw [← in_row.mp (hs hi)]
    exact excess hc hT P (pos i hi))
  rw [← mul_sum,← mul_sum,sum_sub_distrib (f:=usable L),sum_const,nsmul_eq_mul] at h'
  rw [sum_const,nsmul_eq_mul] at h
  exact h'.trans_le (mul_le_mul_of_nonneg_left (by linarith only [h]) (d.positive _).le)

theorem residual_forest (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (hs : S ⊆ row L j) (hr : S ⊆ residual L pay A) :
    ∃ f g : Fin L.m → Piece (n+1), ∃ r : Fin L.m → ℕ, Set.InjOn f S ∧
      ∀ i ∈ S, f i ∈ group L i ∧ g i ∈ group L i ∧
        ∀ k ∈ S, g i = f k → r k < r i :=
  distinct hs fun i hi => (show (2:ℝ) < 2.01 by norm_num).trans
    (available hc hT P (mem_filter.mp (mem_filter.mp (hr hi)).1).2)

end Row

def Nested (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ k, (L.site k).level < (L.site i).level ∧ (L.site k).P ⊆ (L.site i).P

theorem nested_of_nonplain (off : ¬Plain L i) : Nested L i := by
  unfold Plain at off
  push Not at off
  obtain ⟨k,lt,meet⟩ := off
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp meet
  have hk : a ∈ (L.site k).P := by
    rcases mem_union.mp ha with hu|hv
    · exact (L.end_cell (i:=k) (show L.U k ∈ (L.step k).ends from mem_insert_self ..)).2 hu
    exact (L.end_cell (i:=k) (show L.V k ∈ (L.step k).ends from
      mem_insert_of_mem (mem_singleton_self _))).2 hv
  exact ⟨k,lt,(L.site k).upper.mono (L.site i).upper (by omega) hk hb⟩

theorem top_joined (hT : Bands.Greedy L.priorityKey T)
    {U V : Piece (n+1)} (hU : U ∈ (L.localPlan (L.site i)).final)
    (hV : V ∈ (L.localPlan (L.site i)).final)
    (same : cluster (L.site i).graph (L.localPlan (L.site i)).final U =
      cluster (L.site i).graph (L.localPlan (L.site i)).final V) :
    part L (Route.top L i) U = part L (Route.top L i) V := by
  obtain ⟨u,hu⟩ := (final_cell hU).1.nonempty
  obtain ⟨v,hv⟩ := (final_cell hV).1.nonempty
  rw [part_eq (top_band L i) (i:=i) rfl (final_cell hU).1 hu,
      part_eq (top_band L i) (i:=i) rfl (final_cell hV).1 hv]
  exact span_eq_iff.mpr (Triangle.final_prefix rfl hU hV hu hv same)

def Separated (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
    part L (Route.top L i) X.A ≠ part L (Route.top L i) Y.A ∧
    ∃ t ∈ (L.localPlan (L.site i)).steps, t.live ⊆ (L.step i).rest ∧
      0 < t.increase (L.site i) ∧
      cluster (L.site i).graph t.live X.A = cluster (L.site i).graph t.live Y.A ∧
      cluster (L.site i).graph t.rest X.A ≠ cluster (L.site i).graph t.rest Y.A

theorem geometry_of_pos (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) (pos : 0 < pay i)
    (off : ¬plainSplit L i) :
    Nested L i ∨ Separated L i := by
  obtain ⟨_,_,far,split,_,_⟩ := P.pending i pos
  by_cases flat : Plain L i
  · right
    let X : L.Anchor i (L.U i) (anchorMass L i) := chooseAnchor far (full _) (mem_insert_self ..)
    let Y : L.Anchor i (L.V i) (anchorMass L i) :=
      chooseAnchor far (full _) (mem_insert_of_mem (mem_singleton_self _))
    have apart : part L (Route.top L i) X.A ≠ part L (Route.top L i) Y.A :=
      fun e => off (plain_of_pair far flat X Y e split (full _))
    obtain ⟨p,hX⟩ := mem_filter.mp X.final
    obtain ⟨q,hY⟩ := mem_filter.mp Y.final
    have same : cluster (L.site i).graph (L.step i).rest X.A =
        cluster (L.site i).graph (L.step i).rest Y.A := by
      rw [← Bands.Region.Step.cluster_at (L.avail i).principal (mem_filter.mp p).1,
        ← Bands.Region.Step.cluster_at (L.avail i).principal (mem_filter.mp q).1]
    exact ⟨X,Y,apart,(L.localPlan _).later_separation (L.in_plan i) hX hY same
      (fun eq => apart (top_joined hT hX hY eq))⟩
  exact .inl (nested_of_nonplain flat)

theorem geometry (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) (hi : i ∈ residual L pay A) :
    Nested L i ∨ Separated L i := by
  obtain ⟨h,off⟩ := mem_filter.mp hi
  obtain ⟨_,pos⟩ := mem_filter.mp h
  exact geometry_of_pos hT full P ((boost_nn L i).trans_lt pos) off

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.row_bound
#print axioms Reservations.Manuscript.Sparse.residual_forest
#print axioms Reservations.Manuscript.Sparse.geometry
