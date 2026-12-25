import CloudWallStock
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact rational Kruskal decisions by original-city graph search. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable
open Spokes
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500

def ahead (a b : Entry) :=
  decide (b.1.2.1 < a.1.2.1) || (decide (b.1.2.1 = a.1.2.1) &&
    priorIndex (b.1.1.2.1,b.1.2.2) (a.1.1.2.1,a.1.2.2))

def sameLevel (a b : Entry) := decide (b.1.1.1 = a.1.1.1)
def preceding (a b : Entry) := sameLevel a b && (b.2.2.2.1 && ahead a b)

def priorGraph (E : List Entry) (a : Entry) :=
  a.2.2.1 ++ (E.filter (preceding a)).flatMap fun b => [b.1.1.2.2,b.1.1.2.2.swap]

def choose (n : ℕ) (E : List Entry) (a : Entry) :=
  a.2.2.2.1 && !(PathBoard.search n (priorGraph E a) a.1.1.2.2.1).contains a.1.1.2.2.2

def forest (n : ℕ) (E : List Entry) := E.filter (choose n E)
def purchases (n : ℕ) (E : List Entry) := (forest n E).map fun a => a.1.1

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {j k : ℤ} {A : ∀ j, Board L j} {e f : Edge L} {a b : Entry} {E : List Entry}

theorem Fits.named (ha : Fits (A j) hh e a) : Names ((A j).label e) a.1.1.2.2 :=
  ⟨_,_,rfl,ha.label⟩

theorem sameLevel_iff (ha : Fits (A j) hh e a) (hb : Fits (A k) hh f b) :
    sameLevel a b = true ↔ k = j := by
  rw [sameLevel,decide_eq_true_eq,←Rat.cast_inj (α:=ℝ),hb.level,ha.level,
    d.strict_price.injective.eq_iff]

theorem ahead_iff (ha : Fits (A j) hh e a) (hb : Fits (A j) hh f b) :
    ahead a b = true ↔ ((A j).data hh).order f < ((A j).data hh).order e := by
  change _ ↔ toLex ((A j).premium f,toLex (f.1.val,Incidence.pieceIndex f.2)) <
    toLex ((A j).premium e,toLex (e.1.val,Incidence.pieceIndex e.2))
  simp only [ahead,priorIndex,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Prod.Lex.lt_iff,ofLex_toLex,←ha.premium,←hb.premium,Rat.cast_lt,Rat.cast_inj,
    ha.site,hb.site,ha.key,hb.key]

theorem preceding_iff (ha : Fits (A j) hh e a) (hb : Fits (A j) hh f b) :
    preceding a b = true ↔ f ∈ (A j).earlier hh e := by
  rw [preceding,Bool.and_eq_true,Bool.and_eq_true,sameLevel_iff ha hb,
    and_iff_right rfl,hb.cheap,ahead_iff ha hb,Board.earlier,mem_filter]

theorem lowerGraph_sub (A : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (e : Edge L) :
    A.lowerGraph h (A.earlier hh e) ⊆ TSPGap.edgeFinset (n+1) := by
  apply union_subset ((filter_subset _ _).trans (low_subset _ _))
  intro p hp
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
  have mem := (mem_filter.mp (mem_filter.mp hf).1).1
  obtain ⟨u,v,_⟩ := A.point_spec mem
  refine mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp ?_⟩
  intro eq
  exact disjoint_left.mp (A.separate mem (A.P.mem_contacts.mp mem).1) u (eq.symm ▸ v)

namespace Stock
variable (stock : Stock J A hh E)
include stock

theorem priorGraph_spec (hj : j ∈ J) (ha : Fits (A j) hh e a) :
    Records ((A j).lowerGraph h ((A j).earlier hh e)) (priorGraph E a) := by
  intro u v
  rw [Board.lowerGraph,mem_union,priorGraph,List.mem_append,ha.graph u v]
  refine or_congr_right ?_
  rw [List.mem_flatMap,mem_image]
  constructor
  · rintro ⟨b,hb,hp⟩
    obtain ⟨m,p⟩ := List.mem_filter.mp hb
    obtain ⟨k,_,f,w⟩ := stock.sound b m
    have same := (sameLevel_iff ha w).mp (by have z := p; rw [preceding,Bool.and_eq_true] at z; exact z.1)
    subst k
    exact ⟨f,(preceding_iff ha w).mp p,((Mate.named_iff w.named u v).mp hp).symm⟩
  rintro ⟨f,hf,eq⟩
  obtain ⟨b,m,w⟩ := stock.complete j hj f (mem_filter.mp (mem_filter.mp hf).1).1
  exact ⟨b,List.mem_filter.mpr ⟨m,(preceding_iff ha w).mpr hf⟩,
    (Mate.named_iff w.named u v).mpr eq.symm⟩

theorem choose_spec (hj : j ∈ J) (ha : Fits (A j) hh e a) :
    choose (n+1) E a = true ↔ e ∈ ((A j).data hh).forest := by
  rw [choose,Bool.and_eq_true,ha.cheap,Bool.not_eq_true',←Bool.not_eq_true,ha.label,names,
    PathBoard.search_spec (lowerGraph_sub _ hh e) (stock.priorGraph_spec hj ha)]
  constructor
  · exact fun x => ((A j).physical_forest hh x.1).mpr x.2
  intro h
  have he := ((A j).data hh).ranked.sub h
  exact ⟨he,((A j).physical_forest hh he).mp h⟩

theorem listed : Mate.Listed J A hh (purchases (n+1) E) := by
  constructor
  · intro y hy
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp hy
    obtain ⟨m,ch⟩ := List.mem_filter.mp m
    obtain ⟨j,hj,e,w⟩ := stock.sound a m
    exact ⟨j,hj,w.level,e,(stock.choose_spec hj w).mp ch,w.site.symm,w.named⟩
  intro j hj e he
  obtain ⟨a,m,w⟩ := stock.complete j hj e (mem_filter.mp (((A j).data hh).ranked.sub he)).1
  exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨m,(stock.choose_spec hj w).mpr he⟩),
    w.level,w.site.symm,w.named⟩
end Stock
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.listed
