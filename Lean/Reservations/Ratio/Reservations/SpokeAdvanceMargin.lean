import Reservations.SpokeAdvanceOmissions

/-! Use the original integrated local slack on unselected steps.
This estimate is uniform in the number of omitted secondary links.
It retains the actual costs of the principal attachment and the mate. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 1800000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {i : Fin L.m}
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "μ" => Windows.floorPrice d

def weight (i : Fin L.m) (e : Label n) := if e = W.plan.a i then (L.trial i).b else 1

include hT in
theorem weighted_count (i : Fin L.m) (t : ℝ) {S : Labels n}
    (sub : S ⊆ T) (age : ∀ e ∈ S, L.stage e = i.val+1) :
    (∑ e ∈ S.filter (fun e => c e < t), weight W i e) ≤ W.ψ t i + (1+2*(L.trial i).b) := by
  have le : (∑ e ∈ S.filter (fun e => c e < t), weight W i e) ≤
      ∑ e ∈ L.bought T t i, weight W i e := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => ?_)
    · intro e he
      obtain ⟨mem,cheap⟩ := mem_filter.mp he
      exact mem_inter.mpr ⟨sub mem,mem_filter.mpr ⟨mem_filter.mpr
        ⟨subset_edgeFinset_of_isSpanningTree hT.tree (sub mem),cheap⟩,age e mem⟩⟩
    exact ite_nonneg (L.nonnegative i).2.2.1 zero_le_one
  have count : (∑ e ∈ L.bought T t i, weight W i e) = (L.bought T t i).card -
      (if c (W.plan.a i) < t then 1-(L.trial i).b else 0 : ℝ) := by
    have eq (e : Label n) : weight W i e = 1 - if e = W.plan.a i then 1-(L.trial i).b else 0 := by
      rw [weight];split <;> ring
    simp_rw [eq]
    have mem : W.plan.a i ∈ L.bought T t i ↔ c (W.plan.a i) < t := by
      simp only [bought,billing,Price.low,mem_inter,mem_filter,(W.in_tree i).1,
        subset_edgeFinset_of_isSpanningTree hT.tree (W.in_tree i).1,(W.mate i).1,and_true,true_and]
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq',mem]
  apply (le.trans_eq count).trans
  have a := L.sent_bound t (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  have b := L.sent_bound t (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
  have price := W.total_low i t
  have correction : (0:ℝ) ≤ (if c (W.plan.alt i) < t ∧
      t ≤ min (c (W.plan.a i)) (c (W.plan.b i)) then 1 else 0) := by split <;> norm_num
  unfold Realized.ψ Realized.charge excess
  unfold cap at a b
  unfold Incidence.Trial.z at a b ⊢
  by_cases under : c (W.plan.a i) < t
  · simp only [under,ite_true] at price ⊢
    linarith only [a,b,price,correction]
  simp only [under,ite_false] at price ⊢
  linarith only [a,b,price,correction]

include hc hT in
theorem weighted_margin (hh : h ∈ Set.Ioc 0 0.07204) (lev : (L.site i).level = j)
    {S : Labels n} (sub : S ⊆ T) (age : ∀ e ∈ S, L.stage e = i.val+1) :
    (∑ e ∈ S, max 0 (ceiling d j h - δ e) * weight W i e) ≤
      W.balance i + μ j * h * (1+2*(L.trial i).b) := by
  let G := insert (ceiling d j h) L.points
  have hg : L.points ⊆ G := subset_insert _ _
  have hl : d.s j ∈ G := by rw [←lev];exact hg (L.lower_point i)
  have hr : ceiling d j h ∈ G := mem_insert_self _ _
  have w := window d j hh
  obtain ⟨f,hf,_,hs⟩ := d.weights G (by
    intro t ht
    rcases mem_insert.mp ht with rfl|q
    · exact w.pos.le
    exact L.nonneg_points hc t q)
  have cost : d.compress (ceiling d j h) - d.compress (d.s j) = μ j*h := by
    have clip : d.adjusted (ceiling d j h) = ceiling d j h := by
      rw [d.adjusted_eq,d.base_eq w.1.le (Windows.inside_band d j hh.2)]
      exact max_eq_left (floor_ceiling _ _ hh.1.le)
    have base : d.adjusted (d.s j) = μ j := by
      rw [d.adjusted_eq,d.base_at]
      exact max_eq_right (Windows.floor_ge _ _)
    rw [d.compress_edge w.1.le (Windows.inside_band d j hh.2),d.compress_edge
      (le_refl (d.s j)) (d.strict_price (by omega)),sub_sub_sub_cancel_right,clip,base,ceiling]
    ring
  have bound (t : ℝ) (ht : t ∈ G) :
      f t * (if d.s j < t ∧ t ≤ ceiling d j h then
        ∑ e ∈ S.filter (fun e => c e < t), weight W i e else 0) ≤
      f t * (if i ∈ L.active t then W.ψ t i else 0) +
        (if d.s j < t ∧ t ≤ ceiling d j h then f t else 0)*(1+2*(L.trial i).b) := by
    by_cases step : d.s j < t ∧ t ≤ ceiling d j h
    · have active : i ∈ L.active t := (show Band d j t from ⟨step.1,step.2.trans w.2⟩).active lev
      rw [ite_eq_left step,ite_eq_left step,ite_eq_left active,← mul_add]
      exact mul_le_mul_of_nonneg_left (weighted_count hT W i t sub age) (hf _ ht)
    rw [ite_eq_right step,ite_eq_right step,mul_zero,zero_mul,add_zero]
    exact mul_nonneg (hf _ ht) (ite_nonneg (W.ψ_nonneg hT _ _) le_rfl)
  have pay := sum_le_sum bound
  rw [width_sum hg hs hc j hh hl hr (sub.trans (subset_edgeFinset_of_isSpanningTree hT.tree)),
    sum_add_distrib,W.balance_on hg hs,←sum_mul,d.layer_interval hs hl hr w.1.le,cost] at pay
  refine le_trans (le_of_eq (sum_congr rfl ?_)) pay
  intro e he
  have band := (L.stage_spec (age e he)).1.1.trans (congrArg d.s lev)
  have lo : μ j ≤ δ e := (d.adjusted_window (d.band_eq.mp band).1 (d.band_eq.mp band).2).1
  rw [widthLeft,max_eq_right lo]

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.weighted_margin

namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 1450000
set_option maxRecDepth 7150
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {i : Fin L.m}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "μ" => Windows.floorPrice d
local notation "𝑋" => total J A hh hT W

def capped (i : Fin L.m) (j : ℤ) (h : ℝ) :=
  W.balance i + μ j * h * (1+2*(L.trial i).b) -
    max 0 (ceiling d j h - δ (W.plan.a i)) * (L.trial i).b -
    max 0 (ceiling d j h - δ (W.plan.b i))

include hc in
theorem debit_capped (lev : (L.site i).level = j)
    (stay : W.plan.a i ∉ 𝑋 j) (keep : W.plan.b i ∉ 𝑋 j) :
    debit J A hh hT W j i ≤ capped W i j h := by
  let S := (𝑋 j).filter fun e => L.stage e = i.val+1
  let U := insert (W.plan.a i) (insert (W.plan.b i) S)
  have valid : U ⊆ T ∧ ∀ e ∈ U, L.stage e = i.val+1 := by
    have both : ∀ e ∈ U, e ∈ T ∧ L.stage e = i.val+1 := by
      intro e he
      rcases mem_insert.mp he with rfl|hb
      · exact ⟨(W.in_tree i).1,(W.mate i).1⟩
      rcases mem_insert.mp hb with rfl|mem
      · exact ⟨(W.in_tree i).2,(W.second i).1⟩
      obtain ⟨m,st⟩ := mem_filter.mp mem
      exact ⟨(mem_filter.mp (mem_sdiff.mp m).1).1,st⟩
    exact ⟨fun _ h => (both _ h).1,fun _ h => (both _ h).2⟩
  have bound := weighted_margin hc hT W hh lev valid.1 valid.2
  have diff : W.plan.b i ≠ W.plan.a i := by
    intro eq
    exact Nat.one_ne_zero ((W.second i).2.1.symm.trans
      ((congrArg L.kind eq).trans (W.mate i).2.1))
  have missing : W.plan.a i ∉ insert (W.plan.b i) S := by
    exact fun p => stay (mem_filter.mp ((mem_insert.mp p).resolve_left (Ne.symm diff))).1
  have absent : W.plan.b i ∉ S := fun p => keep (mem_filter.mp p).1
  have eq : (∑ e ∈ S, max 0 (ceiling d j h - δ e) * weight W i e) =
      debit J A hh hT W j i := by
    rw [debit,←sum_filter]
    refine sum_congr rfl fun e he => ?_
    have ne : e ≠ W.plan.a i := fun eq => stay (eq ▸ (mem_filter.mp he).1)
    rw [weight,ite_eq_right ne,mul_one]
  rw [sum_insert missing,sum_insert absent,eq,weight,ite_eq_left rfl,weight,
    ite_eq_right diff,mul_one] at bound
  unfold capped
  linarith only [bound]

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.debit_capped
