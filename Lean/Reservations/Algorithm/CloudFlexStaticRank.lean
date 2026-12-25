import CloudFlexStaticSample
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Index comparisons using schedule data

Events are ordered by increasing price, number of live children,
and least city in the first child. Counting cities below every
member computes the last coordinate even if an input is unsorted.
-/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut
set_option maxHeartbeats 1300000
set_option maxRecDepth 9900

abbrev Source := Evaluation × Keys
abbrev Stamp := ℚ × Index

def smaller (A : City) (i : ℕ) := (A.filter fun j => !(decide (i < j))).isEmpty
def least (n : ℕ) (A : City) := ((List.range n).filter (smaller A)).length
def stamp (g : Evaluation) : Stamp :=
  (g.1.2,(distinctCells g.1.1.1 g.2.1.2.1).length,least g.1.1.1 g.2.1.1.1)

def lowerStamp (a b : Stamp) :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) &&
    (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 < b.2.2))))

def priorSite (r s : Source) := lowerStamp (stamp r.1) (stamp s.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {i j : Fin L.m} {g : Evaluation} {r s : Source}

def smallest (L : d.Schedules hx) (i : Fin L.m) :=
  (L.U i).min' (L.U_cell i).nonempty

def Ordered (L : d.Schedules hx) := ∀ i j, i < j ↔
  (L.site i).level < (L.site j).level ∨
  ((L.site i).level = (L.site j).level ∧
   ((L.step i).live.card < (L.step j).live.card ∨
    ((L.step i).live.card = (L.step j).live.card ∧ smallest L i < smallest L j)))

theorem least_eq (h : Snapshot L i g) : least g.1.1.1 g.2.1.1.1 = (smallest L i).val := by
  let u := smallest L i
  have hu : u ∈ L.U i := min'_mem _ _
  have side : Side (L.U i) g.2.1.1.1 := side_of_members h.atStep.first
  let K := (List.range (n+1)).filter (smaller g.2.1.1.1)
  have eq : K.toFinset = Finset.range u.val := by
    ext j
    simp only [K,List.mem_toFinset,List.mem_filter,List.mem_range,smaller,
      List.isEmpty_iff,List.filter_eq_nil_iff,Bool.not_eq_true',decide_eq_false_iff_not,
      not_not,mem_range]
    constructor
    · exact fun h => h.2 _ ((side u).mpr hu)
    intro lt
    refine ⟨lt.trans u.isLt,fun k hk => ?_⟩
    by_cases bound : k < n+1
    · let v : Fin (n+1) := ⟨k,bound⟩
      have le : u ≤ v := min'_le _ _ ((side v).mp hk)
      exact lt.trans_le le
    exact lt.trans (u.isLt.trans_le (le_of_not_gt bound))
  rw [least,h.size,←List.toFinset_card_of_nodup (show K.Nodup from List.nodup_range.filter _),
    eq,card_range]

theorem count_eq (h : Snapshot L i g) :
    (distinctCells g.1.1.1 g.2.1.2.1).length = (L.step i).rest.card := by
  rw [h.size]
  have nd := distinct_spec (n+1) g.2.1.2.1 [] (by simp)
  have same : ((distinctCells (n+1) g.2.1.2.1).map (members (n+1))).toFinset =
      (L.step i).rest := by
    rw [←h.atStep.rest]
    ext U
    simp only [List.mem_toFinset,distinctCells,nd.2,List.map_nil,List.not_mem_nil,or_false]
  rw [←same,distinctCells,List.toFinset_card_of_nodup nd.1,List.length_map]

theorem live_eq (L : d.Schedules hx) (i : Fin L.m) :
    (L.step i).live.card = (L.step i).rest.card + 2 := by
  have v := L.avail i
  have mem : (L.step i).V ∈ (L.step i).live.erase (L.step i).U :=
    mem_erase.mpr ⟨v.adj.ne.symm,v.right⟩
  have a := card_erase_add_one v.left
  have b := card_erase_add_one mem
  rw [Bands.Region.Step.rest]
  omega

structure SourceAt (W : Realized L T) (i : Fin L.m) (r : Source) : Prop where
  data : Snapshot L i r.1
  first : Names (W.plan.a i) r.2.1
  second : Names (W.plan.b i) r.2.2.1
  alt : Names (W.plan.alt i) r.2.2.2

theorem order_iff (ord : Ordered L) (h : SourceAt W i r) (k : SourceAt W j s) :
    priorSite r s = true ↔ i < j := by
  simp only [priorSite,lowerStamp,stamp,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    count_eq h.data,count_eq k.data,least_eq h.data,least_eq k.data]
  rw [← Rat.cast_lt (K:=ℝ),← Rat.cast_inj (α:=ℝ),h.data.ctx.level,k.data.ctx.level,
    Bands.Region.price,Bands.Region.price,d.strict_price.lt_iff_lt,d.strict_price.injective.eq_iff,
    ord i j,live_eq L i,live_eq L j,Nat.add_lt_add_iff_right,Nat.add_right_cancel_iff]
  rfl

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.order_iff

