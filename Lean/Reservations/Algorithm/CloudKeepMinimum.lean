import CloudKeepHead
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A deterministic cheapest label for each paid adjacency

The rule selects the first minimizing edge in the common ordering
of all unordered pairs, independently of which side is being read.
The only tie agreement needed here concerns the adjacencies for
which the original definition uses an arbitrary minimizing element.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut MetricTSP
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

abbrev Ordered := ℕ × ℕ
abbrev Market := (ℕ × List ℚ) × (Cell × Cell)

def contactList (p : Market) :=
  (edgePairs p.1.1).filter (acrossRow (0,p.2))
def beats (p : Market) (u v : Ordered) :=
  decide (edgeEntry p.1.1 p.1.2 v.1 v.2 < edgeEntry p.1.1 p.1.2 u.1 u.2)
def bottom (p : Market) (u : Ordered) := ((contactList p).filter (beats p u)).isEmpty
def minimum (p : Market) := ((contactList p).filter (bottom p)).headD (0,0)
def endpoint (n : ℕ) (prices : List ℚ) (q : Route) :=
  let y := minimum ((n,prices),q.1)
  if q.1.1.contains y.1 then y.1 else y.2

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d}
    {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
    {r : Fin n} {q : Route} {i : Rows C}
    {cs : List ℚ} {A : Adjacency d}

def lowestAt (A : Adjacency d) (e : Ordered) :=
  ∃ u v : Fin n, e = (u.val,v.val) ∧ s(u,v) ∈ A.labels ∧ c s(u,v) = c A.least

def orderedMinima (A : Adjacency d) :=
  (edgePairs n).filter fun e => decide (lowestAt A e)

def FirstMinimum (d : Bands c x) : Prop :=
  ∀ A : Adjacency d, ∀ u v : Fin n,
    (orderedMinima A).headD (0,0) = (u.val,v.val) → A.least = s(u,v)

theorem ordered_exists (A : Adjacency d) :
    ∃ u v : Fin n, (u.val,v.val) ∈ edgePairs n ∧ A.least = s(u,v) := by
  obtain ⟨⟨u,v⟩,hu,hv,eq⟩ := least_ends d A
  have ne : u ≠ v := fun h => disjoint_left.mp A.sep hu (h.symm ▸ hv)
  rcases lt_or_gt_of_ne ne with huv|hvu
  · exact ⟨u,v,mem_edgePairs_prod.mpr ⟨huv,v.isLt⟩,eq⟩
  exact ⟨v,u,mem_edgePairs_prod.mpr ⟨hvu,u.isLt⟩,eq.trans Sym2.eq_swap⟩

theorem ordered_min_exists (A : Adjacency d) :
    lowestAt A ((orderedMinima A).headD (0,0)) := by
  obtain ⟨u,v,h,eq⟩ := ordered_exists A
  have mem : (u.val,v.val) ∈ orderedMinima A := by
    refine List.mem_filter.mpr ⟨h,decide_eq_true ?_⟩
    exact ⟨u,v,rfl,eq ▸ A.cheapest.1,congrArg c eq.symm⟩
  have hd : (orderedMinima A).headD (0,0) ∈ orderedMinima A := by
    cases he : orderedMinima A with
    | nil => simp [he] at mem
    | cons => simp
  exact of_decide_eq_true (List.mem_filter.mp hd).2

local notation "B" => paidAdj C (Prod.fst i)
local notation "mkt" => ((n,cs), Prod.fst q)

theorem RouteFor.across (h : RouteFor hn C por r i q) (u v : Fin n) :
    acrossRow (0,q.1) (u.val,v.val) = true ↔ s(u,v) ∈ (B).labels := by
  simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    ← mem_members (i:=u),← mem_members (i:=v),Adjacency.labels,mem_betweenEdges_pair,h.start,h.opposite]
  cases hi : i.2 <;> simp only [sideOf,Bool.not_false,Bool.not_true] <;> tauto

theorem RouteFor.minimum_eq (h : RouteFor hn C por r i q) (hc : edgeVec n cs = c) :
    minimum mkt = (orderedMinima B).headD (0,0) := by
  have cost (u v : Fin n) : (edgeEntry n cs u.val v.val:ℝ) = c s(u,v) := by rw [←hc];rfl
  have hit (e : Ordered) (he : e ∈ edgePairs n) : ∃ u v : Fin n, e = (u.val,v.val) := by
    obtain ⟨lt,lt'⟩ := mem_edgePairs_prod.mp he
    exact ⟨⟨_,lt.trans lt'⟩,⟨_,lt'⟩,rfl⟩
  have eq : (contactList mkt).filter (bottom mkt) = orderedMinima B := by
    rw [contactList,List.filter_filter,orderedMinima]
    apply List.filter_congr
    intro e he
    obtain ⟨u,v,rfl⟩ := hit e he
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,h.across,bottom,List.isEmpty_iff,List.filter_eq_nil_iff,
      decide_eq_true_eq]
    constructor
    · rintro ⟨none,hu⟩
      obtain ⟨a,b,hb,eq⟩ := ordered_exists B
      refine ⟨u,v,rfl,hu,le_antisymm ?_ ((B).cheapest.2 _ hu)⟩
      have hl := none (a.val,b.val) (List.mem_filter.mpr
        ⟨hb,(h.across a b).mpr (eq ▸ (B).cheapest.1)⟩)
      rw [beats,decide_eq_true_eq,not_lt,← Rat.cast_le (K:=ℝ),cost,cost] at hl
      exact eq.symm ▸ hl
    rintro ⟨u',v',eq,hu,price⟩
    obtain rfl := Fin.ext (congrArg Prod.fst eq)
    obtain rfl := Fin.ext (congrArg Prod.snd eq)
    refine ⟨?_,hu⟩
    intro t ht
    obtain ⟨ht',hh⟩ := List.mem_filter.mp ht
    obtain ⟨a,b,rfl⟩ := hit t ht'
    rw [beats,decide_eq_true_eq,not_lt,← Rat.cast_le (K:=ℝ),cost,cost,price]
    exact (B).cheapest.2 _ ((h.across _ _).mp hh)
  exact congrArg (fun l => List.headD l (0,0)) eq

theorem RouteFor.endpoint_eq (h : RouteFor hn C por r i q)
    (hc : edgeVec n cs = c) (tie : FirstMinimum d) :
    endpoint n cs q = (fallbackCity B i.2).val := by
  obtain ⟨u,v,eq,_,_⟩ := ordered_min_exists B
  have label := tie B u v eq
  have p := (least_ends d B).choose_spec
  have ne : (least_ends d B).choose.1 ∉ (B).V :=
    fun hh => disjoint_left.mp (B).sep p.1 hh
  have ne' : (least_ends d B).choose.2 ∉ (B).U :=
    fun hh => disjoint_left.mp (B).sep hh p.2.1
  simp only [endpoint,h.minimum_eq hc,eq,List.contains_iff_mem,← mem_members (i:=u),h.start]
  rcases Sym2.eq_iff.mp (label.symm.trans p.2.2) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases hi : i.2 <;> simp [sideOf,fallbackCity,p.1,p.2.1,ne,ne']

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.RouteFor.endpoint_eq
