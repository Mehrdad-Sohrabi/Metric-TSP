import CloudWallAction
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A stage records its mathematical slice, active price and incident row.
The two finite graph searches test the full reconnection obligation. -/
noncomputable section
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open Incidence Incidence.Plan Incidence.Plan.Interleaved
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
set_option quotPrecheck false

variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204} {j : ℤ}
  {A : ∀ j, Board L j} {K : Piece (n+1)} {s : Stage} {E : List Entry}
  {P : Plan (n+1) m} {F : Interleaved P k} {D : MultilevelSchedule F}
  {i : Fin k} {M : RecursiveTSP.Pricing.Edges (n+1)} {cur : Rows}
  {o f : Edge L} {u : OptionPair}

structure Bridge (W : Realized L T) (J : Finset ℤ) (A : ∀ j, Board L j)
    (hh : h ∈ Set.Ioc 0 0.07204) (j : ℤ) (K : Piece (n+1))
    (E : List Entry) (s : Stage) (D : MultilevelSchedule F) (i : Fin k) : Prop where
  stock : Stock J A hh E
  lead : Leads (A j) hh K s.1.1
  menu : Prepared W J A hh j K s.1.2
  row : D.row i = Board.physical menu.call
  active : D.π i = filterPrice A j
  time_eq : D.price i = (A j).instant hh K
  slab : Records (D.N i).toFinset s.2

namespace Bridge
variable (b : Bridge W J A hh j K E s D i)
include b
local notation "R" => (D.row i)
local notation "B" => (A j)

theorem near : Names (R).pin (linkOf (pinned s.1.2)) := by
  obtain ⟨e,_,v,eq⟩ := b.menu.pinned_spec
  rw [b.row,←eq]
  exact v.named

theorem different (v : Fits (B) hh f u.2) :
    distinctChild (n+1) u.2 (pinned s.1.2) = true ↔
      (R).contact ((B).label f) ≠ (R).contact (R).pin := by
  obtain ⟨e,_,w,eq⟩ := b.menu.pinned_spec
  rw [b.row,←eq,distinctChild,Bool.not_eq_true',←Bool.not_eq_true,shares_iff v w]
  rfl

theorem route {x y : Index} {r t : Label (n+1)} (code : Copies M cur)
    (old : Names r x) (new : Names t y) :
    travel (n+1) (liveGraph E s.1.1 s.2 (without x cur)) x y = true ↔
      Connected (RecursiveTSP.Pricing.support (D.subgraph M i r)) r t := by
  rw [MultilevelSchedule.subgraph,b.active,b.time_eq]
  exact travel_iff (b.stock.travel_iff b.menu.included b.lead b.slab (without_spec code old)) old new

theorem allowed_iff (code : Copies M cur) (ho : o ∈ (B).available hh K)
    (hf : f ∈ (B).available hh K) (vo : Fits (B) hh o u.1) (vf : Fits (B) hh f u.2) :
    allowed (n+1) E cur s u = true ↔
      D.Move M i ((B).label o,(R).pin,(B).label f) := by
  have old : Names ((B).label o) (linkOf u.1) := vo.named
  have far : Names ((B).label f) (linkOf u.2) := vf.named
  dsimp only [allowed]
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,b.different (u:=u) vf,
    listed_iff code old,b.route code old b.near,b.route code old far]
  constructor
  · rintro ⟨diff,mem,one,two⟩
    refine ⟨⟨?_,rfl,?_,diff⟩,mem,?_⟩
    · rw [b.row]; exact mem_image_of_mem (B).label ho
    · rw [b.row]; exact mem_image_of_mem (B).label hf
    rintro e (rfl|rfl)
    · exact one
    exact two
  intro h
  exact ⟨h.different,h.mem,h.reconnect _ (.inl rfl),h.reconnect _ (.inr rfl)⟩

theorem found (code : Copies M cur) (live : D.Live i.val M) :
    ∃ u, u ∈ (options s).filter (allowed (n+1) E cur s) := by
  obtain ⟨⟨old,pin,far⟩,mv⟩ := D.exists_move live
  have a := mv.old
  have c := mv.far
  have d : pin = (R).pin := mv.near
  subst pin
  change old ∈ (R).spokes at a
  change far ∈ (R).spokes at c
  rw [b.row] at a c
  obtain ⟨o,ho,rfl⟩ := Board.decode (A:=A j) (hh:=hh) (K:=K) a
  obtain ⟨f,hf,rfl⟩ := Board.decode (A:=A j) (hh:=hh) (K:=K) c
  obtain ⟨x,hx,vo⟩ := b.menu.labels.complete o ho
  obtain ⟨y,hy,vf⟩ := b.menu.labels.complete f hf
  exact ⟨(x,y),List.mem_filter.mpr ⟨options_iff.mpr ⟨hx,hy⟩,
    (b.allowed_iff (u:=(x,y)) code ho hf vo vf).mpr mv⟩⟩

theorem selected (code : Copies M cur) (live : D.Live i.val M) :
    let q := chosenPair (n+1) E cur s
    ∃ t, D.Move M i t ∧ Names t.1 (linkOf q.1) ∧
      Names t.2.1 (linkOf (pinned s.1.2)) ∧ Names t.2.2 (linkOf q.2) := by
  intro q
  obtain ⟨u,hu⟩ := b.found code live
  have m : q ∈ (options s).filter (allowed (n+1) E cur s) := Receipt.head_mem default u hu
  obtain ⟨mem,test⟩ := List.mem_filter.mp m
  obtain ⟨x,y⟩ := options_iff.mp mem
  obtain ⟨o,ho,vo⟩ := b.menu.labels.sound _ x
  obtain ⟨f,hf,vf⟩ := b.menu.labels.sound _ y
  exact ⟨_,(b.allowed_iff (u:=q) code ho hf vo vf).mp test,vo.named,b.near,vf.named⟩

theorem moves {p : Fin m → PairRow} {ord : List PairRow}
    (side : Side (F.U (D.atTest i)) (treeJob s.1.2).2.2)
    (rows : ValidRows P.a P.b P.U p) (order : ord = (descending m m).map p) (xs : Rows) :
    D.Advances i xs (pulse (n+1) E ord xs s) := by
  intro M live code
  obtain ⟨t,mv,o,near,far⟩ := b.selected code live
  exact ⟨t,mv,evaluate_spec code rows order side (without_spec code o) near far⟩
end Bridge
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Bridge.moves
