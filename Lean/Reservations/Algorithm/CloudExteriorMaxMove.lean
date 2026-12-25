import CloudExteriorDecideFuture
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The computed local winner is valid and sufficient for the
chosen number of positions. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 9100

variable {n : ℕ} {xs costs : List ℚ} {F : List Pair} {P U : Cell} {K : Cells} {s : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {H : Edges (n+1)} {T : Sample n} {i j : RootLabel n} {counter : Counter}
  {S : Finset (Shore (n+1))} {R D : List Line}
local notation "M" => members (n+1)
local notation "G" => sampled T i j
local notation "W" => firstAttachment T i
local notation "c" => edgeVec (n+1) costs
local notation "xvec" => edgeVec (n+1) xs
local notation "o" => ((T,i,j) : Outcome n)
local notation "C" => RegionList.proposals L T i j
local notation "book" => decode n (responses o)
local notation "g" => (((n,xs),costs,D) : Single)
local notation "r" => ((s,P,K) : Line)

variable (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
local notation "v" => RegionList.v7 L T hx intensityQ_nonneg

attribute [local irreducible] decode reserve
include hx in
theorem bargain9 (counter : Counter) (q : Agenda L D R r S) (past : Ordered (0 : Edges (n+1)) F) :
    ∃ a ∈ orders true (n+1) book F r, (L.v9 T).regional C ∅ 0 (M P) ≤
      (profit counter true g (responses o) F R r a:ℝ) := by
  have idle : skipEdit ∈ orders true (n+1) book F r := List.mem_cons_self ..
  have none : profit counter true g (responses o) F R r skipEdit = 0 := by
    simp [profit,wages,skipEdit]
  by_cases hi : (L.v9 T).regional C ∅ 0 (M P) ≤ 0
  · exact ⟨_,idle,by rw [none,Rat.cast_zero];exact hi⟩
  have active : (C (M P)).Nonempty := by
    by_contra! empty
    apply hi
    simp [Potential.regional,Potential.layer,empty]
  obtain ⟨Y,hy,best⟩ := exists_max_image (C (M P)) (L.full9 T (M P)) active
  have child := (mem_filter.mp hy).1
  rw [← q.row.cells,List.mem_toFinset,List.mem_map] at child
  obtain ⟨U,hu,rfl⟩ := child
  obtain ⟨d,eq⟩ := equipped («o»:=o) hx (decoded o) q.row hu hy
  have le : (L.v9 T).regional C ∅ 0 (M P) ≤ d.nine := by
    rw [eq.ninth]
    apply (L.v9 T).current_bound (M P) 0 (by simp)
    · apply Potential.canonical_measured
      · rw [←eq.ninth,Exchange.Bid.nine]
        exact mul_nonneg (by norm_num) (le_max_left _ _)
      exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mp hy).1))
    intro Y hy'
    simp [Potential.value,Exchange.count]
    exact best Y hy'
  obtain ⟨e,he,valid,gain⟩ := realizable9 d ((not_le.mp hi).trans_le le)
  refine ⟨act U false (code e),(ordered_edit («o»:=o) hx (decoded o) q.row past).mpr
    (.inr ⟨U,hu,hy,d,eq,false,valid,e,he,rfl⟩),?_⟩
  simp only [profit,ite_true,add_zero]
  exact le.trans (gain.trans_eq (wages_eq («o»:=o) d eq.old eq.price eq.rho eq.count false e).symm)

noncomputable def objective (L : RegionList c xvec B) (hx : xvec ∈ subtourLP (n+1))
    (T : Sample n) (i j : RootLabel n) (nine : Bool) (S : Finset (Shore (n+1))) (H : Edges (n+1)) :=
  if nine then ∑ Q ∈ S, (L.v9 T).regional (L.proposals T i j) ∅ 0 Q
  else (L.v7 T hx intensityQ_nonneg).total (L.proposals T i j) S H

attribute [local irreducible] preferred profit orders wages
include hx in
theorem preferred_spec (spec : Counts counter) (hn : 2 ≤ n) (q : Agenda L D R r S)
    (past : Ordered H F) {nine : Bool} (clear : nine = true → H = 0)
    {a : Edit} (ha : a = preferred counter nine g (responses o) F R r) :
    a ∈ orders nine (n+1) book F r ∧
      ∀ J, Ordered J (freshEdges a) →
      objective L hx T i j nine S H ≤ (wages nine n xs costs book r a:ℝ) +
        objective L hx T i j nine (S.erase (M P)) (H + J) := by
  have hd := choose_spec (profit counter nine g (responses o) F R r)
    (orders nine (n+1) book F r) skipEdit
    (List.ne_nil_of_mem (show skipEdit ∈ orders nine (n+1) book F r from by
      rw [orders];exact List.mem_cons_self ..))
  rw [preferred] at ha
  rw [←ha] at hd
  refine ⟨hd.1,?_⟩
  intro J ordered
  cases nine
  · obtain ⟨b,hb,paid⟩ := bargain hx spec hn q past
    have h := paid.trans (Rat.cast_le.mpr (hd.2 b hb))
    rw [quoted hx spec hn q past ordered] at h
    exact h
  rw [clear rfl] at past
  obtain ⟨b,hb,paid⟩ := bargain9 hx counter q past
  have h := paid.trans (Rat.cast_le.mpr (hd.2 b hb))
  simp only [profit,ite_true,add_zero] at h
  simp only [objective,ite_true]
  rw [←add_sum_erase _ _ q.entry]
  exact add_le_add_left h _

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.preferred_spec
