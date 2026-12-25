import CloudExteriorFrozen
import CloudExteriorResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact evaluation of the continuation value during the seven-position
sweep. Every row uses the same fully exposed tree. The only changing
data are the remaining rows and the list of new crossings. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8900

abbrev TailData := Params × Cells × List Pair

def continuing (q : TailData) : Terms Cell State :=
  let p := q.1
  let n := p.1.1
  let xs := p.1.2
  let D := p.2.2.1
  let P := p.2.2.2.1.2
  let R := q.2.1
  let price := p.2.2.2.1.1
  { states := fun _ => states n
    refine := fun E U z => E.condition n p.2.1 price Column.rho p.2.2.2.2.1 p.2.2.2.2.2 P U z
    price := fun U z high => readPrice false high (quote n xs p.2.1 P U price Column.rho intensityQ z)
    rate := fun U b => adjusted (q.2.2.filter (outward P U)).length b
      (noHit n xs intensityQ D P U R) (laterHit n xs intensityQ D P U R) }

def continuation (counter : Counter) (g : Single) (s : List Bool) (R : Cells) (F : List Pair)
    (r : Line) : ℚ :=
  let n := g.1.1
  let p : Params := (g.1,g.2.1,names g.2.2,(r.1,r.2.1),firstRoot n s,nextRoot n s)
  (continuing (p,R,F)).run counter n [] 21 r.2.2 (frozen n s) (false,0) /
    (frozen n s).mass counter n []

def reserve (counter : Counter) (g : Single) (s : List Bool)
    (R : List Line) (F : List Pair) : ℚ :=
  (R.map (continuation counter g s (names R) F)).sum

variable {n : ℕ} {xs costs : List ℚ} {D R : Cells} {P : Cell} {K : Cells} {price : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {counter : Counter} {F : Edges (n+1)} {book : List Pair}

local notation "M" => members (n+1)
local notation "hxvec" => edgeVec (n+1) xs
variable (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (a b : RootLabel n)

noncomputable def residualGrid (L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B)
    (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (a b : RootLabel n) (P : Cell)
    (R : Cells) (F : Edges (n+1)) (T : Sample n) : Layers.Grid Cell :=
  residue (L.v7 T hx intensityQ_nonneg) (M P)
    (exact_hierarchy (hxvec) intensityQ (mergeLabels B) L.children
      (L.fullA T hx intensityQ_nonneg) (L.fullB T hx intensityQ_nonneg) (M P))
    (zones (n+1) R) F (M) (activeChild (name:=M) (P:=M P) L T a b)

theorem adjusted_cast (N : ℕ) (high : Bool) (r z : ℚ) :
    ((adjusted N high r z : ℚ) : ℝ) = adjusted N high (r:ℝ) (z:ℝ) := by
  simp only [adjusted, apply_ite Rat.cast, Rat.cast_zero]
  
theorem continuing_model (hn : 2 ≤ n) (row : RowData L P K price Column.rho)
    (all : zones (n+1) D = B) (nd : (D.map (M)).Nodup) (rd : (R.map (M)).Nodup)
    (extras : Ordered F book) :
    (continuing (((n,xs),costs,D,(price,P),code a.val,code b.val), R, book)).Models
      (residualGrid L hx a b P R F) K := by
  have h := panels_model hx intensityQ_nonneg a b hn row all nd false
  refine ⟨h.cover,h.select,?_⟩
  intro U hu E i hi T ht
  obtain ⟨he,act,priceOk,_⟩ := h.valid U hu E i hi T ht
  refine ⟨he,act,priceOk,?_⟩
  intro high
  change ((adjusted (book.filter (outward P U)).length high
      (noHit n xs intensityQ D P U R) (laterHit n xs intensityQ D P U R):ℚ):ℝ) =
    adjusted (Exchange.count F (outer (M P) (M U))) high
      (Trial.none (zones (n+1) R) ((L.v7 T hx intensityQ_nonneg).rate (M P) (M U)))
      (Trial.once (zones (n+1) R) ((L.v7 T hx intensityQ_nonneg).rate (M P) (M U)))
  rw [adjusted_cast,extras.count_eq (outward_renders (n+1) P U),noHit_eq _ _ _ _ _ _ rd,
    laterHit_eq _ _ _ _ _ _ _ rd,all]
  rfl

attribute [local irreducible] Terms.run continuing frozen
variable {g R' : List Line}
theorem continuation_eq (o : Outcome n) (spec : Counts counter) (hn : 2 ≤ n)
    (row : RowData L P K price Column.rho)
    (all : zones (n+1) (names g) = B) (nd : ((names g).map (M)).Nodup)
    (rd : (R.map (M)).Nodup) (extras : Ordered F book) :
    (continuation counter ((n,xs),costs,g) (responses o) R book (price,P,K):ℝ) =
      (L.v7 o.1 hx intensityQ_nonneg).regional (L.proposals o.1 o.2.1 o.2.2)
        (zones (n+1) R) F (M P) := by
  let E := frozen n (responses o)
  have ready : Terms.Ready (residualGrid L hx o.2.1 o.2.2 P R F) K E (false,0) 21 := by
    intro T _
    exact ⟨by simp [Layers.Grid.valid,limit],active_count L T o.2.1 o.2.2 row.node row.inj⟩
  simp only [continuation,(root_values o).1,(root_values o).2,Rat.cast_div]
  have model := continuing_model hx o.2.1 o.2.2 hn row all nd rd extras
  have val := Terms.run_eq spec model ([] : List (Edge n)) 21 (fun _ h => h) row.nd.of_map ready
  rw [List.map_nil] at val
  rw [val,frozen_value o spec hn]
  unfold residualGrid
  exact residue_eq row.nd.of_map row.inj (active_image L o.1 o.2.1 o.2.2 row.cells)

attribute [local irreducible] continuation
theorem sum_lines (n : ℕ) (Y : List Line) (f : Line → ℚ) (v : Shore n → ℝ)
    (nd : ((names Y).map (members n)).Nodup)
    (each : ∀ a ∈ Y, (f a:ℝ) = v (members n a.2.1)) :
    ((Y.map f).sum:ℝ) = ∑ Q ∈ zones n (names Y), v Q := by
  rw [Rat.cast_list_sum,zones,List.sum_toFinset _ nd]
  simp only [names,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun a ha => each a ha)

theorem reserve_eq (o : Outcome n) (spec : Counts counter) (hn : 2 ≤ n)
    (rows : ∀ r ∈ R', RowData L r.2.1 r.2.2 r.1 Column.rho)
    (all : zones (n+1) (names g) = B) (nd : ((names g).map (M)).Nodup)
    (rd : ((names R').map (M)).Nodup) (extras : Ordered F book) :
    (reserve counter ((n,xs),costs,g) (responses o) R' book:ℝ) =
      (L.v7 o.1 hx intensityQ_nonneg).total (L.proposals o.1 o.2.1 o.2.2)
        (zones (n+1) (names R')) F := by
  let E := zones (n+1) (names R')
  let f := continuation counter ((n,xs),costs,g) (responses o) (names R') book
  let v := (L.v7 o.1 hx intensityQ_nonneg).regional (L.proposals o.1 o.2.1 o.2.2) E F
  exact sum_lines (n+1) R' f v rd
    (fun a ha => continuation_eq hx o spec hn (rows a ha) all nd rd extras)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.reserve_eq
