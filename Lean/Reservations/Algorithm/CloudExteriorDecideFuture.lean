import CloudExteriorDecision
import CloudExteriorSelectEdit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The deterministic winner dominates the conditional mean. The
argument uses the actual list of remaining rows and the actual extra
labels chosen on previous passes. -/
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

structure Agenda (L : RegionList c xvec B) (D R : List Line) (z : Line)
    (S : Finset (Shore (n+1))) : Prop where
  all : zones (n+1) (names D) = B
  nd : ((names D).map (M)).Nodup
  row : RowData L z.2.1 z.2.2 z.1 Column.rho
  rows : ∀ a ∈ R, RowData L a.2.1 a.2.2 a.1 Column.rho
  rd : ((names R).map (M)).Nodup
  sub : S ⊆ B
  entry : M z.2.1 ∈ S
  largest : ∀ Q ∈ S, Q.card ≤ (M z.2.1).card
  tail : zones (n+1) (names R) = S.erase (M z.2.1)

attribute [local irreducible] reserve decode
variable (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
local notation "v" => RegionList.v7 L T hx intensityQ_nonneg

include hx

theorem quoted (spec : Counts counter) (hn : 2 ≤ n)
    (q : Agenda L D R r S) {a : Edit} {J : Edges (n+1)}
    (past : Ordered H F) (new : Ordered J (freshEdges a)) :
    (profit counter false g (responses o) F R r a:ℝ) =
      wages false n xs costs book r a + (v).total C (S.erase (M P)) (H+J) := by
  have val := reserve_eq hx o spec hn q.rows q.all q.nd q.rd (past.append new)
  rw [q.tail] at val
  exact (Rat.cast_add ..).trans (congrArg (fun y => (wages false n xs costs book r a:ℝ)+y) val)

attribute [local irreducible] profit
theorem offers (q : Agenda L D R r S) (past : Ordered H F)
    (hu : U ∈ K) (actU : M U ∈ C (M P))
    {d : Lottery G W (M P) (M U) c xvec} (eq : Equipped L hx o P U s book d)
    (w : Draw (M P) (M U)) :
    ∃ a ∈ orders false (n+1) book F r, ∃ J, Ordered J (freshEdges a) ∧ J ≤ alternate w ∧
      d.score (Exchange.count H (outer (M P) (M U))) w ≤ (wages false n xs costs book r a:ℝ) := by
  rcases realizable d (Exchange.count H (outer (M P) (M U))) w with no|⟨b,e,he,legal,low,paid⟩
  · exact ⟨skipEdit,List.mem_cons_self ..,0,⟨[],rfl,rfl⟩,by simp,by simpa [wages,skipEdit] using no⟩
  exact ⟨act U b (code e),(ordered_edit («o»:=o) hx (decoded o) q.row past).mpr
    (.inr ⟨U,hu,actU,d,eq,b,legal,e,he,rfl⟩),addition b e,fresh_eq b e,low,
    paid.trans_eq (wages_eq («o»:=o) d eq.old eq.price eq.rho eq.count b e).symm⟩

theorem bargain (spec : Counts counter) (hn : 2 ≤ n)
    (q : Agenda L D R r S) (past : Ordered H F) :
    ∃ a ∈ orders false (n+1) book F r, (v).total C S H ≤
      (profit counter false g (responses o) F R r a:ℝ) := by
  let site := L.sites T i j
  let h := L.full_match T i j hx intensityQ_nonneg
  have hp : M P ∈ S := q.entry
  have biggest : ∀ Q ∈ S, Q.card ≤ (M P).card := q.largest
  rcases (C (M P)).eq_empty_or_nonempty with empty|active
  · let point : Law Unit := ⟨fun _ => 1, by simp, by simp⟩
    have hs : (v).regional C S H (M P) ≤ point.avg (fun _ => 0) := by
      simp [Potential.regional,Potential.layer,empty,Law.avg_const]
    have risk (Q) (_ : Q ∈ S.erase (M P)) (Y) (_ : Y ∈ C Q) :
        point.avg (fun _ => (Exchange.count (0 : Edges (n+1)) (outer Q Y) : ℝ)) ≤ (v).rate Q Y (M P) := by
      rw [point.avg_const,show Exchange.count (0 : Edges (n+1)) (outer Q Y) = 0 from rfl,Nat.cast_zero]
      exact ((v).prob Q Y (M P)).1
    obtain ⟨_,hh⟩ := (v).choose_outcome site h.disjoint point (fun _ => 0) (by simp)
      q.sub hp risk H (fun _ => 0) hs
    refine ⟨skipEdit,List.mem_cons_self ..,?_⟩
    rw [quoted hx spec hn q past (a:=skipEdit) (J:=0) ⟨[],rfl,rfl⟩]
    simpa [wages,skipEdit] using hh
  obtain ⟨Y,hy,best⟩ := exists_max_image (C (M P)) (fun Y => (v).value (M P) Y H) active
  have ychild := (mem_filter.mp hy).1
  rw [← q.row.cells,List.mem_toFinset,List.mem_map] at ychild
  obtain ⟨U,hu,rfl⟩ := ychild
  obtain ⟨d,eq⟩ := equipped («o»:=o) hx (decoded o) q.row hu hy
  let N := Exchange.count H (outer (M P) (M U))
  have current : (v).regional C S H (M P) ≤ d.draw.avg (d.score N) :=
    ((v).current_bound (M P) H biggest _ ((v).measured_value h (q.sub hp) hy H) best).trans
      ((v).value_le_avg (d:=d) eq.first.symm.le eq.second.symm.le H)
  choose edit member J list low paid using offers hx q past hu hy eq
  have small (w : Draw (M P) (M U)) : (J w).card ≤ 1 := by
    refine le_trans (Multiset.card_le_card (low w)) ?_
    cases w <;> simp [alternate]
  have risk (Q) (hq : Q ∈ S.erase (M P)) (Y) (hy' : Y ∈ C Q) :
      d.draw.avg (fun w => (Exchange.count (J w) (outer Q Y) : ℝ)) ≤ (v).rate Q Y (M P) := by
    have hq' := q.sub (mem_of_mem_erase hq)
    refine le_trans (d.draw.avg_mono fun w => Nat.cast_le.mpr
      (Potential.count_le (low w) (outer Q Y))) ?_
    rw [eq.draw]
    exact intensity_risk site hx intensityQ_nonneg (mergeLabels B) (q.sub hp) hy
      ((L.make T i j hx intensityQ_nonneg).own _ (q.sub hp) _ hy) hq' hy' (L.interval (M P))
  obtain ⟨w,hw⟩ := (v).choose_outcome site h.disjoint d.draw J small q.sub hp risk H _ current
  refine ⟨edit w,member w,?_⟩
  rw [quoted hx spec hn q past (list w)]
  exact hw.trans (add_le_add_left (paid w) _)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.bargain
