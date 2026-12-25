import Reservations.CloudJointCore
import Reservations.CloudJointCut
import Reservations.CloudJointCutMass
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! If the cheap positive contacts of either end are concentrated in an
early piece, that end can be added to the piece's cut. No condition on
the later schedule or on the lower regions is needed. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Grid Discount.Cutoff Matching
open Early Early.Concentration PriceIntervals
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {U V K J : Piece (n+1)} {t : ℝ} {j : ℤ}

/-- A single end suffices. The strict positivity test excludes contacts
which are present in the interval graph but carry no load. -/
def Focused (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ U ∈ (L.step i).ends, ∃ K ∈ group L i, ∀ V ∈ neighbors L i,
    0 < (L.site i).link U V → part L (base L i) V = K

theorem focus_of_own (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (pos : 0 < pay i) (hu : U ∈ (L.step i).ends)
    (X : L.Anchor i U (anchorMass L i)) (all : Bypass.Own L i (base L i) U X.A) :
    Focused L i := by
  have hp := (P.pending _ pos).2.1
  have hit := (anchor_amount hc hT (P.tight _ pos).1 hu X).1
  refine ⟨U,hu,_,mem_image_of_mem _ hit,?_⟩
  intro V hv h
  exact all V (Bypass.contact hp hu (mem_filter.mp hv).1 h)

theorem focus_of_orientation (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (pos : 0 < pay i) (ready : Orient.possible L i) :
    Focused L i := by
  rcases ready with ⟨_,q⟩|⟨_,q⟩
  · obtain ⟨X,_,_,_,_,all⟩ := q.pieces
    exact focus_of_own hc hT P pos (mem_insert_self ..) X all
  obtain ⟨_,Y,_,_,_,all⟩ := q.pieces
  exact focus_of_own hc hT P pos (mem_insert_of_mem (mem_singleton_self _)) Y all

theorem member_captured (hu : U ∈ (L.step i).ends)
    (inside : ∀ V ∈ neighbors L i, 0 < (L.site i).link U V → part L (base L i) V = J)
    (sub : J ⊆ K) :
    (∑ V ∈ neighbors L i, (L.site i).link U V) ≤ pairSum x U K := by
  let B := (neighbors L i).filter fun V => 0 < (L.site i).link U V
  have incl : B ⊆ (L.site i).children :=
    (filter_subset _ _).trans ((filter_subset _ _).trans (L.localPlan _).final_sub)
  have sum : (∑ V ∈ B, (L.site i).link U V) = ∑ V ∈ neighbors L i, (L.site i).link U V := by
    refine sum_subset (filter_subset _ _) fun V hv no => ?_
    exact le_antisymm (not_lt.mp fun h => no (mem_filter.mpr ⟨hv,h⟩)) ((L.site i).link_nn hx _ _)
  have all : B.biUnion id ⊆ K := by
    intro a ha
    obtain ⟨V,hV,ha⟩ := mem_biUnion.mp ha
    obtain ⟨hv,h⟩ := mem_filter.mp hV
    apply sub
    rw [← inside V hv h,part_at hv ha]
    exact spanAt_mem.mpr (.refl _)
  rw [← sum]
  refine le_trans ?_ (right_sub (U:=U) hx all)
  rw [← (L.site i).union_mass _ incl]
  exact sum_le_sum fun V hv => link_le (i:=i)
    ((L.avail i).sub (Bands.Region.Step.ends_sub (L.avail i) hu)) (incl hv)

theorem member_paid (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (pos : 0 < pay i) (hu : U ∈ (L.step i).ends)
    (inside : ∀ V ∈ neighbors L i, 0 < (L.site i).link U V → part L (base L i) V = J)
    (sub : J ⊆ K) :
    pay i / 18.55 / (Windows.floorPrice d (L.site i).level * 0.0105) ≤
      2 * pairSum x U K - cutSum x U := by
  obtain ⟨_,hp,far,_,high,small⟩ := P.pending _ pos
  have m := member_mass hp hu
  have split : (∑ V ∈ neighbors L i, (L.site i).link U V) +
      ∑ V ∈ outside L i, (L.site i).link U V =
      ∑ V ∈ (L.localPlan (L.site i)).final, (L.site i).link U V :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← split] at m
  have hn := sitePrice_nonneg L i
  have cap := pool_credit W hc hT hp hu ((by norm_num : (0.025:ℝ) ≤ 0.05).trans high)
    (small.trans_le (mul_le_mul_of_nonneg_left (by norm_num) hn))
  have z : 0 ≤ L.price i * 0.025 := mul_nonneg hn (by norm_num)
  have b := (L.localPlan _).bounded hx (L.in_plan i)
  have upper := (P.tight _ pos).2.trans
    (sub_le_sub (mul_le_mul_of_nonneg_left (far_remainder far) hn) le_rfl)
  exact unit_price (price := L.price i) (d.positive _) (Windows.floor_ge _ _) (b.1.trans b.2)
    (W.balance_nonneg hc hT i)
    (by linarith only [mul_le_mul_of_nonneg_left m z,cap,
      mul_le_mul_of_nonneg_left (member_captured hu inside sub) z]) upper pos

def paidAt (L : d.Schedules hx) (pay : Fin L.m → ℝ) (i : Fin L.m) :=
  if Focused L i then max 0 (pay i) else 0

def funds (L : d.Schedules hx) (pay : Fin L.m → ℝ) (i : Fin L.m) :=
  Early.funds L i + paidAt L pay i / 18.55

def rate (L : d.Schedules hx) (pay : Fin L.m → ℝ) (i : Fin L.m) :=
  funds L pay i / (Windows.floorPrice d (L.site i).level * 0.0105)

def Request (L : d.Schedules hx) (pay : Fin L.m → ℝ) (i : Fin L.m)
    (j : ℤ) (t : ℝ) (K : Piece (n+1)) : Prop :=
  Located L j t K ∧ (∀ C ∈ L.clear t, Disjoint (compVerts C) K) ∧
  ∃ U ⊆ Both L i, rate L pay i + 2 ≤ pairSum x U K ∨
      (¬ Both L i ⊆ U) ∧ rate L pay i ≤ 2 * pairSum x U K - cutSum x U

theorem request (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (w : during d j t) (lev : (L.site i).level = j)
    (pos : 0 < rate L pay i) :
    ∃ K, Request L pay i j t K := by
  by_cases yes : Focused L i ∧ 0 < pay i
  · have split := (P.pending _ yes.2).2.2.2.1
    have eq : rate L pay i = pay i / 18.55 / (Windows.floorPrice d (L.site i).level * 0.0105) := by
      rw [rate,funds,paidAt,ite_eq_left yes.1,max_eq_right yes.2.le,Early.funds,
        ite_eq_right (Early.apart split),zero_add]
    obtain ⟨U,hu,J,hJ,inside⟩ := yes.1
    have hit : J ∈ Early.Concentration.touched L j := mem_biUnion.mpr ⟨i,in_row.mpr lev,hJ⟩
    obtain ⟨loc,sub,free⟩ := follow w hit
    refine ⟨_,loc,free,U,(member_proper hu).1,.inr ⟨(member_proper hu).2,?_⟩⟩
    rw [eq]
    exact member_paid hc hT P yes.2 hu inside sub
  have none : paidAt L pay i = 0 := by
    unfold paidAt
    split
    next h => exact max_eq_left (not_lt.mp (fun hp => yes ⟨h,hp⟩))
    exact rfl
  have on : Together L i := by
    by_contra off
    rw [rate,funds,none,Early.funds,ite_eq_right off,zero_div,zero_add,zero_div] at pos
    exact lt_irrefl _ pos
  have wp : 0 < Windows.floorPrice d (L.site i).level * 0.0105 :=
    mul_pos (Windows.floor_pos _ _) (by norm_num)
  have eq : rate L pay i = gap L i := by
    rw [rate,funds,none,zero_div,add_zero,Early.funds,ite_eq_left on,mul_div_cancel_left₀ _ wp.ne']
  obtain ⟨K,hK⟩ := Early.cluster w lev on
  refine ⟨K,hK.1,hK.2.2,Both L i,Subset.refl _,.inl ?_⟩
  rw [eq,gap] at pos ⊢
  rw [max_eq_right ((lt_max_iff.mp pos).resolve_left (lt_irrefl 0)).le,sub_add_cancel]
  exact cluster_mass hK

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.member_paid
#print axioms Reservations.Manuscript.Sparse.Shore.request
