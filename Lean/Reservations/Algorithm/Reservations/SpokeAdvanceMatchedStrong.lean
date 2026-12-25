import Reservations.SpokeAdvanceMatchedPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The tested terminal receives at least one unit of early mass.
When the concentration levy is large the balance is tighter and
at least 1.10 units remain on the same terminal. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
variable {pay : Fin L.m → ℝ}
local notation "amt" => Early.Concentration.amount
local notation "raw" => Early.Concentration.totalAt
local notation "levy" => Early.Concentration.levy

open Bands.Region.Schedule


def Strong (L : d.Schedules hx) (i : Fin L.m) :=
  ∃ K ∈ sockets L 0.025 i, 1 ≤ (amt) L i K ∧
    (0.28 ≤ (levy) L i → 1.10 ≤ (amt) L i K)

theorem captured (hp : L.Principal i) (ha : A ∈ (L.step i).ends)
    (inside : ∀ V ∈ L.finalContactsAt i A, part L (Early.base L i) V = K) :
    ∑ V ∈ Early.neighbors L i, (L.site i).link A V ≤ (amt) L i K := by
  let q := (Early.Concentration.positive L i).filter fun V => part L (Early.base L i) V = K
  have sub : q ⊆ Early.neighbors L i := (filter_subset _ _).trans (filter_subset _ _)
  have le (V) : (L.site i).link A V ≤ (L.site i).load (L.step i) V := by
    rcases mem_insert.mp ha with rfl|h
    · exact le_add_of_nonneg_right ((L.site i).link_nn hx _ _)
    rw [mem_singleton.mp h]
    exact le_add_of_nonneg_left ((L.site i).link_nn hx _ _)
  have same : ∑ V ∈ q, (L.site i).link A V =
      ∑ V ∈ Early.neighbors L i, (L.site i).link A V := by
    refine sum_subset sub fun V hv no => ?_
    refine le_antisymm (not_lt.mp fun pos => no ?_) ((L.site i).link_nn hx _ _)
    have adj : (L.site i).graph.Adj A V :=
      by_contra fun h => pos.ne ((L.site i).link_zero h).symm
    have hf := (mem_filter.mp hv).1
    have ha' := (L.localPlan _).after _ (L.in_plan i) hf
    have touch : V ∈ L.finalContactsAt i A :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨(L.avail i).single hp ha' ha adj.symm,adj⟩,hf⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,pos.trans_le (le _)⟩,inside V touch⟩
  exact same.symm.trans_le (sum_le_sum fun V _ => le V)

theorem endpoint_amount (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (ha : A ∈ (L.step i).ends)
    (inside : ∀ V ∈ L.finalContactsAt i A, part L (Early.base L i) V = K)
    (mass : 1.158 - Bands.Region.Schedule.high (L.site i) (L.step i) ≤ ∑ e ∈ L.finalLabels i A, x e) :
    L.price i * 0.025 * (1.158 - Bands.Region.Schedule.high (L.site i) (L.step i)) ≤
      L.price i * 0.025 * (amt) L i K + W.balance i := by
  have hp := (direct_off L pr.far.1.2.1).1
  have unit := sitePrice_nonneg L i
  have cap := Early.pool_credit W hc hT hp ha (by linarith only [pr.high])
    (by linarith only [pr.small,unit])
  have split : (∑ V ∈ Early.neighbors L i, (L.site i).link A V) +
      ∑ V ∈ Early.outside L i, (L.site i).link A V =
      ∑ V ∈ (L.localPlan (L.site i)).final, (L.site i).link A V :=
    sum_filter_add_sum_filter_not _ _ _
  rw [primary_labels _ _ ha hp,← split] at mass
  have hn : 0 ≤ L.price i * 0.025 := mul_nonneg unit (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left mass hn,
    mul_le_mul_of_nonneg_left (captured hp ha inside) hn,cap]

theorem strong_budget (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (split : Early.Split L i) (pos : boost L i < pay i) :
    L.price i * 0.194775 * (levy) L i + 14.55 * W.balance i +
      L.price i * 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) < L.price i * 0.062563 := by
  rw [boost,Early.funds,ite_eq_right (Early.apart split),sub_zero] at pos
  have p : farRemainder L i ≤ 0.062563 - 2.6 * Bands.Region.Schedule.high (L.site i) (L.step i) := by
    rw [farRemainder]
    linarith only [fund_nn pr.far,(L.valid i).2.1,(L.valid i).2.2.2,
      savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  have fl : L.price i * 0.0105 * (levy) L i ≤ Early.Concentration.funds L i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Windows.floor_ge _ _) (by norm_num))
      (Early.Concentration.levy_nn L i)
  linarith only [pr.due,fl,pos,mul_le_mul_of_nonneg_left p (sitePrice_nonneg L i)]

theorem strong_of_terminal (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (split : Early.Split L i) (pos : boost L i < pay i)
    (ha : A ∈ (L.step i).ends) (hk : K ∈ sockets L 0.025 i)
    (inside : ∀ V ∈ L.finalContactsAt i A, part L (Early.base L i) V = K)
    (mass : 1.158 - Bands.Region.Schedule.high (L.site i) (L.step i) ≤ ∑ e ∈ L.finalLabels i A, x e) :
    Strong L i := by
  have lower := endpoint_amount W hc hT pr ha inside mass
  have upper := strong_budget W hc hT pr split pos
  have unit : 0 < L.price i := d.positive _
  have hb := W.balance_nonneg hc hT i
  have hn := mul_nonneg unit.le (Early.Concentration.levy_nn L i)
  have hp := mul_nonneg unit.le ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  refine ⟨K,hk,?_,?_⟩
  · apply le_of_mul_le_mul_left _ unit
    linarith only [upper,lower,pr.small,hb,hn,unit]
  intro big
  apply le_of_mul_le_mul_left _ unit
  linarith only [upper,lower,mul_le_mul_of_nonneg_left big unit.le,hp,hb,unit]

theorem strong_left (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pr : Charge W pay i)
    (split : Early.Split L i) (pos : boost L i < pay i) (ready : ∃ Z, Ready L i 0.025 Z) :
    Strong L i := by
  obtain ⟨X,Y,ex,ey,_,all⟩ := (at_bin ready).pieces
  have cost := (top_costs pr.far (full _) X Y (ex.trans ey.symm)).1
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  apply strong_of_terminal W hc hT pr split pos hu
    (K:=part L (Early.base L i) X.A) (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨X.final,X.heavy⟩))) all
  have m := L.deficit_eq i
  rw [rate_trial] at m
  have a : 0 ≤ cutSum x (L.step i).U - 2 :=
    (L.site i).child_excess hx ((L.avail i).sub (L.avail i).left)
  change _ ≤ ∑ e ∈ L.finalLabels i (L.step i).U, x e
  linarith only [cost,a,m,(L.valid i).2.2.2,show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]]

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.strong_left
