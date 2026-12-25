import CloudExteriorQuote
import CloudExteriorRates
import CloudExteriorSparseProof
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Connecting each decoded cell to a depth-21 integration program. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200

def readPrice (nine high : Bool) (p : Prices) :=
  if nine then p.2.2 else if high then p.1 else min p.1 p.2.1

def readRate (nine high : Bool) (a b : ℚ) :=
  if nine then (if high then 1 else 0) else if high then a else b

def panels (nine : Bool) (n : ℕ) (xs costs : List ℚ) (D : Cells)
    (P : Cell) (s ρ lam : ℚ) (a b : Pair) : Terms Cell State where
  states _ := states n
  refine E U z := E.condition n costs s ρ a b P U z
  price U z high := readPrice nine high (quote n xs costs P U s ρ lam z)
  rate U high := readRate nine high (noHit n xs lam D P U D) (oneHit n xs lam D P U)

variable {n : ℕ} {xs costs : List ℚ} {D : Cells} {P : Cell} {K : Cells} {s ρ lam : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {counter : Counter}

local notation "M" => members (n+1)
structure RowData (L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B)
    (P : Cell) (K : Cells) (s ρ : ℚ) : Prop where
  node : M P ∈ B
  price : (s:ℝ) = L.price (M P)
  extra : (ρ:ℝ) = L.ρ
  nd : (K.map (M)).Nodup
  cells : (K.map (M)).toFinset = L.children (M P)

theorem RowData.mem (h : RowData L P K s ρ) {U : Cell} (hu : U ∈ K) :
    M U ∈ L.children (M P) :=
  h.cells ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hu)

theorem RowData.inj (h : RowData L P K s ρ) : Set.InjOn (M) (K.toFinset : Set Cell) :=
  fun u hu v hv => (List.nodup_map_iff_inj_on h.nd.of_map).mp h.nd
    u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)

variable (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (hl : 0 ≤ (lam:ℝ))
    (a b : RootLabel n)

noncomputable def grid (L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B)
    (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (hl : 0 ≤ (lam:ℝ))
    (a b : RootLabel n) (P : Cell) (nine : Bool) (T : Sample n) : Layers.Grid Cell :=
  if nine then layerGrid (L.v9 T) (M P) (exact_hierarchy (edgeVec (n+1) xs) 0 (mergeLabels B) L.children (L.full9 T) (L.full9 T) (M P)) ∅ (M)
    (activeChild (name:=M) (P:=M P) L T a b)
  else layerGrid (L.v7 T hx hl) (M P) (exact_hierarchy (edgeVec (n+1) xs) lam (mergeLabels B) L.children (L.fullA T hx hl) (L.fullB T hx hl) (M P)) B (M)
    (activeChild (name:=M) (P:=M P) L T a b)



theorem grid_active (nine : Bool) (T : Sample n) (U : Cell) :
    (grid L hx hl a b P nine T).active U ↔ M U ∈ L.proposals T a b (M P) := by
  cases nine <;> rfl

theorem grid_covered (row : RowData L P K s ρ) (nine : Bool) (T : Sample n) :
    (grid L hx hl a b P nine T).covers K := by
  cases nine <;> simp only [grid,Bool.false_eq_true,ite_true,ite_false] <;>
    apply layerGrid_covers <;> rw [Potential.levels,row.cells] <;> rfl

theorem RowData.prices (h : RowData L P K s ρ) (T : Sample n) {U : Cell} (hu : U ∈ K) :
    let r := quote n xs costs P U s ρ lam (snapshot costs s ρ a b P U T)
    ((r.1:ℝ),(r.2.1:ℝ),(r.2.2:ℝ)) =
      (L.fullA T hx hl (M P) (M U), L.fullB T hx hl (M P) (M U), L.full9 T (M P) (M U)) := by
  obtain ⟨d,hp,hu',hs,hr⟩ := L.checked _ h.node _ (h.mem hu)
  have low : ∀ e ∈ Exchange.inner (M P) (M U), (s:ℝ) ≤ edgeVec (n+1) costs e := by
    rw [h.price,hs,hp,hu']
    exact d.floor
  have q := quote_eq xs costs P U s ρ lam a b T hx hl
    (by rw [h.price,hs]; exact d.base) (by rw [h.extra,hr]; exact d.extra) low
  simpa only [h.price,h.extra,RegionList.fullA,RegionList.fullB,RegionList.full9] using q

theorem panel_price (row : RowData L P K s ρ) (nine : Bool) (T : Sample n) {U : Cell} (hu : U ∈ K)
    (high : Bool) :
    ((panels nine n xs costs D P s ρ lam (code a.val) (code b.val)).price U
      (snapshot costs s ρ a b P U T) high:ℝ) = (grid L hx hl a b P nine T).price U high := by
  have q := row.prices hx hl a b T hu
  have f := congrArg Prod.fst q
  have g := congrArg (fun z => z.2.1) q
  have j := congrArg (fun z => z.2.2) q
  dsimp only at f g j
  cases nine <;> cases high <;>
    simp only [panels,readPrice,grid,Bool.false_eq_true,ite_true,ite_false,layerGrid,
      Rat.cast_min,f,g,j,RegionList.v7,RegionList.v9,hierarchyPotential,Potential.canonical,min_self]

theorem panel_rate (zones_eq : zones (n+1) D = B) (nd : (D.map (M)).Nodup)
    (nine : Bool) (T : Sample n) (U : Cell) (high : Bool) :
    ((panels nine n xs costs D P s ρ lam (code a.val) (code b.val)).rate U high:ℝ) =
      (grid L hx hl a b P nine T).rate U high := by
  cases nine <;> cases high <;>
    simp only [panels,readRate,grid,Bool.false_eq_true,ite_true,ite_false,layerGrid,
      noHit_eq _ _ _ _ _ _ nd,oneHit_eq _ _ _ _ _ _ nd,zones_eq,
      RegionList.v7,RegionList.v9,hierarchyPotential,Potential.canonical,Rat.cast_zero,Rat.cast_one]
  all_goals simp [Trial.none,Trial.once]

theorem panels_model (hn : 2 ≤ n) (row : RowData L P K s ρ)
    (zones_eq : zones (n+1) D = B) (nd : (D.map (M)).Nodup) (nine : Bool) :
    (panels nine n xs costs D P s ρ lam (code a.val) (code b.val)).Models
      (grid L hx hl a b P nine) K := by
  refine ⟨grid_covered hx hl a b row nine,?_,?_⟩
  · intro U hu E T he act
    rw [grid_active] at act
    let z := snapshot costs s ρ a b P U T
    have hz : z ∈ states n := snapshot_mem hn costs s ρ a b act
    refine ⟨z,?_⟩
    have eq : (states n).filter (fun i => i == z) = [z] := by
      rw [List.filter_beq,List.count_eq_one_of_mem (states_nd n) hz]
      rfl
    rw [←eq]
    refine List.filter_congr fun i hi => ?_
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq,beq_iff_eq]
    change (E.condition _ _ _ _ _ _ _ _ _).Holds T ↔ _
    rw [condition_iff hn costs s ρ a b row.node (row.mem hu) E i hi T]
    simp only [he,act,true_and,z,eq_comm]
  intro U hu E i hi T ht
  obtain ⟨he,act,rfl⟩ := (condition_iff hn costs s ρ a b row.node (row.mem hu) E i hi T).mp ht
  exact ⟨he,(grid_active hx hl a b nine T U).mpr act,panel_price hx hl a b row nine T hu,
    panel_rate hx hl a b zones_eq nd nine T U⟩

theorem panels_eq (spec : Counts counter) (hn : 2 ≤ n) (row : RowData L P K s ρ)
    (zones_eq : zones (n+1) D = B) (nd : (D.map (M)).Nodup) (nine : Bool)
    (l : List (Edge n)) (E : Event) :
    ((panels nine n xs costs D P s ρ lam (code a.val) (code b.val)).run
      counter n (l.map code) 21 K E (false,0):ℝ) =
    treeMean l E (fun T => if nine then
      (L.v9 T).regional (L.proposals T a b) ∅ 0 (M P) else
      (L.v7 T hx hl).regional (L.proposals T a b) B 0 (M P)) := by
  have ready : Terms.Ready (grid L hx hl a b P nine) K E (false,0) 21 := by
    intro T _
    refine ⟨by simp [Layers.Grid.valid,limit],?_⟩
    cases nine <;> exact active_count L T a b row.node row.inj
  rw [Terms.run_eq spec (panels_model hx hl a b hn row zones_eq nd nine) l 21
    (fun _ h => h) row.nd.of_map ready]
  apply treeMean.agree
  intro T _
  cases nine <;> simp only [grid,limit,Bool.false_eq_true,ite_true,ite_false] <;>
    exact layerGrid_eq row.nd.of_map row.inj (active_image L T a b row.cells)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.panels_eq
