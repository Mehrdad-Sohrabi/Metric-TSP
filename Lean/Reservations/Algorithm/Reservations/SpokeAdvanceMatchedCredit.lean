import Reservations.SpokeAdvanceMatchedPrice
import Reservations.SpokeAdvanceMergedRows
import Reservations.SpokeAdvanceConcentrationIntegral
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Site-local facts for the matching comparison. A surviving site
sends at least 0.68 inexpensive mass into each terminal, and its own
concentration levy is strictly below 0.322. -/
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

def boost (L : d.Schedules hx) (i : Fin L.m) :=
  18.55 * (Early.Concentration.funds L i - Early.funds L i)

theorem boost_nn (L : d.Schedules hx) (i : Fin L.m) : 0 ≤ boost L i :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (Early.Concentration.stronger L i))

def retainedSites (W : Realized L T) (pay : Fin L.m → ℝ) :=
  (quickSet W pay).filter fun i => boost L i < pay i

theorem retained_active (W : Realized L T) (pay : Fin L.m → ℝ) :
    Active L (retainedSites W pay) 0.025 :=
  ⟨by constructor <;> norm_num,fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2.1.far,
    fun _ h => from_left (mem_filter.mp (mem_filter.mp h).1).2.2.2⟩

theorem anchor_amount (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (hu : A ∈ (L.step i).ends)
    (X : L.Anchor i A (anchorMass L i)) :
    X.A ∈ Early.Concentration.positive L i ∧
      0.68 ≤ (amt) L i (part L (Early.base L i) X.A) := by
  let R := L.site i
  have he := L.final_sub _ _ X.final
  have small : L.contactPremium i A X.A ≤ 0.025 := by
    have h := anchor_credit hc hT pr hu X
    have hn : L.price i ≤ L.adjustedUnit i := Windows.floor_ge d _
    by_contra! high
    have lo := mul_lt_mul_of_pos_left high (L.adjustedUnit_pos i)
    linarith only [pr.small,lo,h,hn,sitePrice_nonneg L i]
  have cost : c (L.anchorLink he) ≤ Early.base L i := by
    apply (d.adjusted_ge _).trans
    change Windows.clipped d (L.anchorLink he) ≤ _
    rw [Routed.clip_contact hu he,fee_at_anchor X]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl small) (L.adjustedUnit_pos _).le
  obtain ⟨a,ha,u,hu',eq⟩ := (mem_filter.mp (mem_inter.mp (L.anchorLink_spec he).1).1).2
  have both : a ∈ Early.Both L i := by
    change A ∈ insert (L.U i) {L.V i} at hu
    rcases mem_insert.mp hu with rfl|h
    · exact mem_union_left _ ha
    rw [mem_singleton.mp h] at ha
    exact mem_union_right _ ha
  have no : u ≠ a := fun eq =>
    disjoint_left.mp (L.final_disjoint (mem_filter.mp X.final).2 hu) hu' (eq.symm ▸ ha)
  have near : Early.Near L i X.A := by
    refine ⟨u,hu',a,both,no,?_⟩
    rw [Sym2.eq_swap,←eq]
    exact cost
  have le : R.link A X.A ≤ R.load (L.step i) X.A := by
    change A ∈ insert (L.U i) {L.V i} at hu
    rcases mem_insert.mp hu with rfl|h
    · exact le_add_of_nonneg_right (R.link_nn hx _ _)
    obtain rfl := mem_singleton.mp h
    exact le_add_of_nonneg_left (R.link_nn hx _ _)
  have mass := ((mass_bound L i).trans X.heavy).trans le
  have hit : X.A ∈ Early.Concentration.positive L i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp X.final).2,near⟩,
      lt_of_lt_of_le (by norm_num) mass⟩
  exact ⟨hit,mass.trans (single_le_sum
    (f:=fun V => R.load (L.step i) V)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.le)
    (mem_filter.mpr ⟨hit,rfl⟩))⟩

structure AnchorSets (L : d.Schedules hx) (i : Fin L.m) : Prop where
  split : Early.Split L i
  two : ∃ X Y, X ≠ Y ∧ sockets L 0.025 i = {X,Y}
  heavy : ∀ K ∈ sockets L 0.025 i, 0.68 ≤ (amt) L i K
  inside : ∀ K ∈ sockets L 0.025 i, K.Nonempty ∧ K ⊆ (L.site i).P

theorem scene_anchors (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pr : Charge W pay i)
    (ready : Scene L i 0.025 (chamber L 0.025 i)) : AnchorSets L i := by
  obtain ⟨X,Y,_,_,ne⟩ := ready.pieces
  obtain ⟨x,hx⟩ := anchor_amount hc hT pr (mem_insert_self ..) X
  obtain ⟨y,hy⟩ := anchor_amount hc hT pr (mem_insert_of_mem (mem_singleton_self _)) Y
  let U := part L (Early.base L i) X.A
  let V := part L (Early.base L i) Y.A
  have pair : sockets L 0.025 i = {U,V} := by
    ext K
    rw [sockets,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro (p|q)
      · obtain ⟨A,hA,rfl⟩ := mem_image.mp p
        have e := (anchor_exists pr.far (full _) (mem_insert_self ..)).unique
          (mem_filter.mp hA) ⟨X.final,X.heavy⟩
        rw [e]
        exact .inl rfl
      obtain ⟨A,hA,rfl⟩ := mem_image.mp q
      have e := (anchor_exists pr.far (full _)
        (mem_insert_of_mem (mem_singleton_self _))).unique (mem_filter.mp hA) ⟨Y.final,Y.heavy⟩
      rw [e]
      exact .inr rfl
    rintro (rfl|rfl)
    · exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨X.final,X.heavy⟩))
    exact .inr (mem_image_of_mem _ (mem_filter.mpr ⟨Y.final,Y.heavy⟩))
  have within {A} (ha : A ∈ (L.localPlan (L.site i)).final) :
      let B := part L (Early.base L i) A
      B.Nonempty ∧ B ⊆ (L.site i).P := by
    intro B
    obtain ⟨u,hu⟩ := (final_cell ha).1.nonempty
    refine ⟨⟨u,part_contains (Early.base_band L i) ha hu⟩,?_⟩
    intro v hv
    unfold B at hv
    rw [part_eq (Early.base_band L i) (i:=i) rfl (final_cell ha).1 hu] at hv
    exact prefix_in (Early.base_band L i) (spanAt_mem.mp hv) ((final_cell ha).2 hu)
  refine ⟨⟨X.A,(mem_filter.mp x).1,(mem_filter.mp x).2,
      Y.A,(mem_filter.mp y).1,(mem_filter.mp y).2,ne⟩,⟨U,V,ne,pair⟩,?_,?_⟩
  · intro K hk
    rw [pair,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact hx
    exact hy
  intro K hk
  rw [pair,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact within (mem_filter.mp X.final).2
  exact within (mem_filter.mp Y.final).2

theorem anchors (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hi : i ∈ quickSet W pay) : AnchorSets L i := by
  obtain ⟨_,_,pr,ready⟩ := mem_filter.mp hi
  exact scene_anchors W hc hT full pr (from_left ready)

theorem levy_of_split (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Charge W pay i) (split : Early.Split L i) (pos : boost L i < pay i) :
    (levy) L i < 0.322 := by
  rw [boost,Early.funds,ite_eq_right (Early.apart split),sub_zero] at pos
  have q := (L.localPlan _).bounded hx (L.in_plan i)
  have p := (far_remainder pr.far).trans (sub_le_self _ (mul_nonneg (by norm_num) (q.1.trans q.2)))
  have le := mul_le_mul_of_nonneg_left p (sitePrice_nonneg L i)
  have floor : L.price i * 0.0105 * (levy) L i ≤ Early.Concentration.funds L i :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Windows.floor_ge _ _) (by norm_num))
      (Early.Concentration.levy_nn L i)
  by_contra! high
  linarith only [le,pr.due,floor,pos,W.balance_nonneg hc hT i,
    mul_le_mul_of_nonneg_left high (sitePrice_nonneg L i),sitePrice_nonneg L i]

theorem small_levy (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hi : i ∈ retainedSites W pay) :
    (levy) L i < 0.322 := by
  obtain ⟨hi,pos⟩ := mem_filter.mp hi
  exact levy_of_split W hc hT (mem_filter.mp hi).2.2.1 (anchors W hc hT full hi).split pos

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.small_levy
