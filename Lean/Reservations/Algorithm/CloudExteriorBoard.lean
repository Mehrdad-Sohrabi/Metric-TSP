import CloudExteriorSetup
import CloudExteriorModes
import CloudJointMarket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! One exact maximization problem at each node, with a common
representation for the seven- and nine-position constructions.
The first Boolean means a non-idle edit, the second a substitution. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec edgePairs)
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8400

abbrev Edit := Bool × Cell × Bool × Pair
def skipEdit : Edit := (false,[],false,(0,0))
def act (U : Cell) (swap : Bool) (e : Pair) : Edit := (true,U,swap,e)

def menu (m : ℕ) (P U : Cell) (swap : Bool) :=
  ((edgePairs m).filter (inward P U)).map (act U swap)

def ordersFor (nine : Bool) (m : ℕ) (book F : List Pair) (P U : Cell) :=
  let N := (F.filter (outward P U)).length
  let k := (book.filter (inward P U)).length
  let rows := fun b => if permitted nine N k b then menu m P U b else []
  if activeRow m book P U then rows false ++ rows true else []

def orders (nine : Bool) (m : ℕ) (book F : List Pair) (r : Line) :=
  skipEdit :: r.2.2.flatMap (ordersFor nine m book F r.2.1)

def freshEdges (a : Edit) := if a.2.2.1 then [a.2.2.2] else []

def wages (nine : Bool) (n : ℕ) (xs cs : List ℚ) (book : List Pair) (r : Line) (a : Edit) :=
  let P := r.2.1
  let U := a.2.1
  let e := a.2.2.2
  let removed := book.filter (inward P U)
  let z := childWeight n xs P U
  let p := markup n cs r.1 removed
  let y := entry n cs e
  if a.1 then
    if removed.length = 1 then unitGain nine a.2.2.1 r.1 Column.rho z p y
    else groupGain a.2.2.1 r.1 Column.rho z p y (repairCount (n+1) book P U)
  else 0

def better {α : Type} (q : (ℚ × α) × ℚ × α) := decide (q.1.1 < q.2.1)
def choose {α : Type} (price : α → ℚ) (A : List α) (fallback : α) :=
  (Paper.Cable.Market.best better (A.map fun a => (price a,a)) (0,fallback)).2

theorem choose_spec {α : Type} (price : α → ℚ) (A : List α) (fallback : α) (ne : A ≠ []) :
    choose price A fallback ∈ A ∧ ∀ a ∈ A, price a ≤ price (choose price A fallback) := by
  classical
  let S := A.map fun a => (price a,a)
  have live : A.toFinset.Nonempty := by
    obtain ⟨u,h⟩ := List.exists_mem_of_ne_nil A ne
    exact ⟨u,List.mem_toFinset.mpr h⟩
  obtain ⟨a,ha,best⟩ := exists_max_image A.toFinset price live
  have hit : (price a,a) ∈ S.filter (Paper.Cable.Market.unbeaten better S) := by
    refine List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_toFinset.mp ha),?_⟩
    rw [Paper.Cable.Market.unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff]
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact mt of_decide_eq_true (not_lt_of_ge (best b (List.mem_toFinset.mpr hb)))
  have mem : Paper.Cable.Market.best better S (0,fallback) ∈
      S.filter (Paper.Cable.Market.unbeaten better S) := by
    unfold Paper.Cable.Market.best
    generalize S.filter (Paper.Cable.Market.unbeaten better S) = L at hit ⊢
    cases L with
    | nil => simp at hit
    | cons b l => simp [List.getD_eq_getElem?_getD]
  obtain ⟨hq,ok⟩ := List.mem_filter.mp mem
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp hq
  rw [Paper.Cable.Market.unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff] at ok
  have win : choose price A fallback = b := congrArg Prod.snd eq.symm
  rw [win]
  refine ⟨hb,fun y hy => not_lt.mp ?_⟩
  have hh := ok (price y,y) (List.mem_map_of_mem hy)
  rw [←eq] at hh
  exact mt (fun h => decide_eq_true h) hh

variable {n : ℕ} {U P : Cell} {K : Cells} {price : ℚ} {e : Label n}
  {b nine : Bool} {book F : List Pair}

theorem mem_menu {a : Edit} :
    a ∈ menu n P U b ↔ ∃ e ∈ Exchange.inner (members n P) (members n U), a = act U b (code e) := by
  rw [menu,←code_order,List.filter_map,List.map_map,List.mem_map]
  constructor
  · rintro ⟨e,h,rfl⟩
    exact ⟨e,(inward_renders n P U e).mp (List.mem_filter.mp h).2,rfl⟩
  rintro ⟨e,h,rfl⟩
  exact ⟨e,List.mem_filter.mpr ⟨(in_order e).mpr (internalEdges_subset_edgeFinset _
    (mem_inter.mp h).2),(inward_renders n P U e).mpr h⟩,rfl⟩

theorem mem_orders {a : Edit} :
    a ∈ orders nine n book F (price,P,K) ↔
      a = skipEdit ∨ ∃ U ∈ K, activeRow n book P U = true ∧
        ∃ b : Bool, permitted nine (F.filter (outward P U)).length
          (book.filter (inward P U)).length b = true ∧
        ∃ g ∈ Exchange.inner (members n P) (members n U), a = act U b (code g) := by
  simp only [orders,List.mem_cons,List.mem_flatMap,ordersFor]
  apply or_congr_right
  apply exists_congr
  intro V
  apply and_congr_right
  intro _
  by_cases h : activeRow n book P V = true
  · rw [ite_eq_left h,and_iff_right h,List.mem_append]
    have branch (k : Bool) {p : Bool} :
        a ∈ (if p then menu n P V k else []) ↔
          p = true ∧ ∃ g ∈ Exchange.inner (members n P) (members n V), a = act V k (code g) := by
      cases p <;> simp [mem_menu]
    rw [branch,branch]
    exact ⟨fun z => z.elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩),
      by rintro ⟨(_|_),z⟩; exact .inl z; exact .inr z⟩
  simp [h]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.choose_spec
#print axioms Reservations.Exterior.Code.mem_orders
