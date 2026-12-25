import Reservations.SpokeExperiment
import Reservations.JointOmission
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Realizing the spoke weights on physical interval contacts
The children with positive large-member rise have positive mass,
survive the present removal, and have an available interval edge.
Their sum is precisely the large-member increment in the local bill.
-/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
open Bands.Region.Schedule (thresholdQ)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)

/-- The selection test (S1), before using the weaker tent in the site bill. -/
def spokeSaving (i : Fin L.m) := (Sites.spokeLine (exactRate L rx i)
  (exactSmall L rx i + exactLarge L rx i) : ℝ)

theorem spokeSaving_eq (i : Fin L.m) :
    spokeSaving L rx i = (Sites.lam:ℝ)*(available L i-1.101) -
      2.70*((L.trial i).z+0.07220) := by
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  rw [spokeSaving,Sites.spokeLine,Rat.cast_sub,Rat.cast_mul,Rat.cast_sub,Rat.cast_mul,
    high_alpha_cast hu,Rat.cast_sub,Rat.cast_add,exactTotal_cast,Rat.cast_add,Rat.cast_one,
    exactRate_cast,Rat.cast_mul,Rat.cast_add,exactRate_cast,available]
  norm_num [Sites.lambdaS]

theorem selected_line (i : Fin L.m) (h : highSingle L i) (full : (L.localPlan (L.site i)).Full)
    (hz : 0.61 ≤ (L.trial i).z) (pos : 0 < spokeSaving L rx i) :
    L.price i * (highImprovement L rx i - highUnused L rx i + spokeCharge L rx i) ≤
      Spokes.s7 L (L.price i) (highLargeInc L) i := by
  let diff := highUnused L rx i - min (highUnused L rx i) (debit L i)
  have bound : (cQ:ℝ)*(available L i - highLargeInc L i) ≤ diff :=
    (spare L rx i h hz).trans (sub_le_sub_left (min_le_right _ _) _)
  have credit := basic_price hz pos (spokeSaving_eq L rx i).le
    (sub_nonneg.mpr (min_le_left _ _)) bound
  rw [omitted_term]
  apply mul_le_mul_of_nonneg_left _ (sitePrice_nonneg L i)
  unfold diff at credit
  linarith only [credit,charge_bound L rx i h full hz,spokeSaving_eq L rx i,line_estimate L rx i hz]

def activeSpokes :=
  univ.filter fun i => highSingle L i ∧ 0.61 ≤ (L.trial i).z ∧ (L.trial i).z ≤ 0.70 ∧ 0 < spokeSaving L rx i

def atLevel (j : ℤ) :=
  (activeSpokes L rx).filter fun i => (L.site i).level = j

def weight (i : Fin L.m) := (L.localPlan (L.site i)).largeRise (L.step i) (largerEnd L i)
def children (i : Fin L.m) :=
  ((L.localPlan (L.site i)).highPositive (L.step i)).filter fun v => 0 < weight L i v

theorem members {i : Fin L.m} {v : Piece (n+1)} (hv : v ∈ children L i) :
    v ∈ (L.localPlan (L.site i)).contributes ∧ v ∈ (L.step i).rest ∧ 0 < weight L i v := by
  have e := (mem_filter.mp (mem_filter.mp hv).1).1
  exact ⟨e,(L.localPlan (L.site i)).after _ (L.in_plan i) (mem_filter.mp e).1,
    (mem_filter.mp hv).2⟩

theorem capacity {i : Fin L.m} {v : Piece (n+1)} (hi : highSingle L i) (hv : v ∈ children L i) :
    weight L i v ≤ (L.site i).link (largerEnd L i) v := by
  have h := high_pair L i hi
  have e := (L.localPlan (L.site i)).high_large hx (L.in_plan i) h (members L hv).1
  have hn : 0 ≤ (L.trial i).z := (by norm_num [Column.fH] : (0:ℝ) ≤ fH).trans hi.1
  have hu := (Incidence.alpha_interval Incidence.paperPolicy.theta_nn
    Incidence.paperPolicy.theta_lt hn (rate_ceiling L i)).2
  exact e.trans (mul_le_of_le_one_left ((L.site i).link_nn hx _ _) hu)

theorem contact {i : Fin L.m} {v : Piece (n+1)} (hi : highSingle L i) (hv : v ∈ children L i) :
    (L.contactEdges i (largerEnd L i) v).Nonempty := by
  have h := (members L hv).2.2.trans_le (capacity L hi hv)
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  unfold contactEdges at he
  unfold Bands.Region.link at h
  rw [he,sum_empty,ite_self] at h
  exact (lt_irrefl _ h)

theorem weights_sum (i : Fin L.m) : (∑ v ∈ children L i, weight L i v) = highLargeInc L i := by
  unfold highLargeInc Bands.Region.Schedule.largeTotal
  apply sum_subset (filter_subset _ _)
  intro v hv hn
  have he := not_lt.mp (fun hp : 0 < weight L i v => hn (mem_filter.mpr ⟨hv,hp⟩))
  exact le_antisymm he ((L.localPlan (L.site i)).high_split_nn hx (L.step i) (largerEnd L i) v).1

def contacts (j : ℤ) : Spokes.SiteContacts L (Spokes.scale (D.s j)) where
  sites := atLevel L rx j
  A := smallerEnd L
  B := largerEnd L
  children := children L
  wt := weight L
  ends := by
    intro i _
    unfold Ends smallerEnd largerEnd
    split
    · exact Or.inl ⟨rfl,rfl⟩
    exact Or.inr ⟨rfl,rfl⟩
  high := fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2.2.1
  sub := fun _ _ _ hv => (members L hv).2.1
  adjacent := fun _ hi _ hv => contact L (mem_filter.mp (mem_filter.mp hi).1).2.1 hv
  cap := fun _ hi _ hv => capacity L (mem_filter.mp (mem_filter.mp hi).1).2.1 hv
  nonneg := fun _ _ _ hv => (members L hv).2.2.le
  same := by
    intro i hi
    rw [adjustedUnit,price,(mem_filter.mp hi).2]
    rfl

theorem levels_sum (f : Fin L.m → ℝ) :
    (∑ j ∈ (activeSpokes L rx).image (fun i => (L.site i).level),
      ∑ i ∈ (contacts L rx j).sites, f i) = ∑ i ∈ activeSpokes L rx, f i := by
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (fun i => (L.site i).level) hi) f

#print axioms contacts
#print axioms weights_sum
end Reservations.Assembly.Discount
