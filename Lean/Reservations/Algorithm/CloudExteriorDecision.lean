import CloudExteriorBoard
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The row comparison attains the local objective plus the exact
value of all remaining nodes for the seven-position sweep. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable {n : ℕ} {xs costs : List ℚ} {book F : List Pair} {P U : Cell} {K : Cells} {s : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {o : Outcome n} {nine : Bool}
local notation "M" => members (n+1)
local notation "G" => sampled (Prod.fst o) (Prod.fst (Prod.snd o)) (Prod.snd (Prod.snd o))
local notation "W" => firstAttachment (Prod.fst o) (Prod.fst (Prod.snd o))
local notation "c" => edgeVec (n+1) costs
local notation "x" => edgeVec (n+1) xs

theorem fresh_eq (b : Bool) (e : Label n) :
    Ordered (addition b e) (freshEdges (act U b (code e))) := by
  cases b
  · exact ⟨[],rfl,rfl⟩
  exact ⟨[e],rfl,rfl⟩

theorem wages_eq (d : Lottery G W (M P) (M U) c x)
    (old : Ordered d.t.L.val (book.filter (inward P U)))
    (hs : (s:ℝ) = d.s) (hr : (Column.rho:ℝ) = d.ρ)
    (hk : repairCount (n+1) book P U = d.k) (b : Bool) (e : Label (n+1)) :
    (wages nine n xs costs book (s,P,K) (act U b (code e)):ℝ) = fee d nine b e := by
  have premium : (markup n costs s (book.filter (inward P U)):ℝ) = d.t.premium := by
    rw [old.markup,hs]
    rfl
  cases b <;> simp only [Bool.false_eq_true,ite_false,wages,act,ite_true,old.length,fee,unitGain,groupGain,
    apply_ite Rat.cast,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_min,
    Rat.cast_natCast,Rat.cast_zero,Rat.cast_ofNat,premium,childWeight_eq,
    entry_real,hk,hs,hr]

structure Equipped (L : RegionList c x B) (hx : x ∈ subtourLP (n+1))
    (o : Outcome n) (P U : Cell) (s : ℚ) (book : List Pair)
    (d : Lottery (sampled o.1 o.2.1 o.2.2) (firstAttachment o.1 o.2.1) (M P) (M U) c x) : Prop where
  old : Ordered d.t.L.val (book.filter (inward P U))
  extra : Ordered d.t.A (repairs n costs P U s Column.rho book)
  price : (s:ℝ) = d.s
  rho : (Column.rho:ℝ) = d.ρ
  count : repairCount (n+1) book P U = d.k
  first : d.A = L.fullA o.1 hx intensityQ_nonneg (M P) (M U)
  second : d.B = L.fullB o.1 hx intensityQ_nonneg (M P) (M U)
  ninth : d.nine = L.full9 o.1 (M P) (M U)
  draw : d.draw = alternateLaw (L.interval (M P)) hx intensityQ_nonneg (M P) (M U)

variable {hx : x ∈ subtourLP (n+1)} {H : Edges (n+1)} {a : Edit}

theorem equipped (hx : x ∈ subtourLP (n+1))
    (data : Ordered G book) (row : RowData L P K s Column.rho) (hu : U ∈ K)
    (act : M U ∈ L.proposals o.1 o.2.1 o.2.2 (M P)) :
    ∃ d, Equipped L hx o P U s book d := by
  obtain ⟨d,old,extra,price,rho,count,first,second,ninth,draw⟩ :=
    rowLottery hx data row hu act
  exact ⟨d,old,extra,price,rho,count,first,second,ninth,draw⟩

theorem ordered_edit (hx : x ∈ subtourLP (n+1))
    (data : Ordered G book) (row : RowData L P K s Column.rho) (past : Ordered H F) :
    a ∈ orders nine (n+1) book F (s,P,K) ↔
    a = skipEdit ∨ ∃ U ∈ K, M U ∈ L.proposals o.1 o.2.1 o.2.2 (M P) ∧
      ∃ d, Equipped L hx o P U s book d ∧
      ∃ b, permitted nine (Exchange.count H (outer (M P) (M U))) d.t.L.card b = true ∧
      ∃ g ∈ Exchange.inner (M P) (M U), a = act U b (code g) := by
  rw [mem_orders]
  apply or_congr_right
  apply exists_congr
  intro V
  apply and_congr_right
  intro hv
  rw [activeRow_iff data row hv,past.count_eq (outward_renders (n+1) P V)]
  apply and_congr_right
  intro h
  constructor
  · obtain ⟨d,ed⟩ := equipped hx data row hv h
    rw [ed.old.length]
    exact fun a => ⟨d,ed,a⟩
  rintro ⟨d,ed,hb⟩
  rw [ed.old.length]
  exact hb

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.ordered_edit
#print axioms Reservations.Exterior.Code.wages_eq
