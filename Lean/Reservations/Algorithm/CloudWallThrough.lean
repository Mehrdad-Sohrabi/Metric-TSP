import CloudWallAgendaTime
import CloudWallRun
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The variable part of the switching graph consists of exactly the
current copies of all level contacts through the instant under test. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open Incidence.Plan.Interleaved
set_option maxHeartbeats 1500000
set_option maxRecDepth 10500

def cited (a b : Entry) := sameLevel a b && timely a.1.2.1 b
def allCited (E : List Entry) (a : Entry) :=
  mirror ((E.filter (cited a)).map linkOf)
def windowRows (E : List Entry) (a : Entry) (g : Rows) :=
  (mirror g).filter (allCited E a).contains
def liveGraph (E : List Entry) (a : Entry) (slab fixed : Rows) :=
  (slab ++ windowRows E a fixed).filter fun e => !(decide (e.1 = e.2))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {j : ℤ} {A : ∀ j, Board L j} {K : Piece (n+1)} {a b : Entry}
  {e : Edge L} {E : List Entry} {g slab : Rows}
  {M N : RecursiveTSP.Pricing.Edges (n+1)}

theorem cited_iff (v : Leads (A j) hh K a) (u : Fits (A j) hh e b) :
    cited a b = true ↔ (A j).premium e ≤ (A j).instant hh K := by
  have t := v.time
  obtain ⟨f,w,_⟩ := v
  rw [cited,Bool.and_eq_true,sameLevel_iff w u,and_iff_right rfl,timely,
    decide_eq_true_eq,←Rat.cast_le (K:=ℝ),t,u.premium]

theorem filterPrice_eq (he : e ∈ (A j).P.contacts) :
    filterPrice A j ((A j).label e) = (A j).premium e := by
  obtain ⟨_,_,eq,lo,up⟩ := (A j).point_spec he
  rw [filterPrice,ite_eq_left (And.intro (d.band_eq.mpr ⟨lo,up⟩) (mem_image_of_mem _ he)),
    Board.premium,contactPremium,Bands.Schedules.price,
    (A j).level _ ((A j).P.mem_contacts.mp he).1,eq]

namespace Stock
variable (stock : Stock J A hh E) (hj : j ∈ J) (v : Leads (A j) hh K a)
include stock hj v

theorem allCited_iff (p q : Fin (n+1)) :
    (p.val,q.val) ∈ allCited E a ↔ filterPrice A j s(p,q) ≤ (A j).instant hh K := by
  have mem : (p.val,q.val) ∈ allCited E a ↔
      ∃ b ∈ E.filter (cited a), (p.val,q.val) ∈ [linkOf b,(linkOf b).swap] := by
    simp only [allCited,mirror,List.mem_append,List.mem_map,List.map_map,
      Function.comp_apply,List.mem_cons,List.not_mem_nil,or_false,eq_comm (a:=(p.val,q.val))]
    grind
  rw [mem]
  constructor
  · rintro ⟨b,hb,u⟩
    obtain ⟨m,r⟩ := List.mem_filter.mp hb
    obtain ⟨k,_,f,w⟩ := stock.sound b m
    have same : k = j := by
      have y := v.desc.1
      rw [cited,Bool.and_eq_true,sameLevel,decide_eq_true_eq] at r
      exact d.strict_price.injective (w.level.symm.trans ((congrArg Rat.cast r.1).trans y))
    subst k
    rw [(Mate.named_iff w.named p q).mp u,filterPrice_eq w.mem]
    exact (cited_iff v w).mp r
  intro low
  have included : s(p,q) ∈ (A j).P.contacts.image (A j).label := by
    have cut := (Board.trigger v.due).2.1
    rw [filterPrice] at low
    split at low
    · rename_i on;exact on.2
    linarith only [low,cut,hh.2]
  obtain ⟨f,m,eq⟩ := mem_image.mp included
  obtain ⟨b,hb,w⟩ := stock.complete _ hj f m
  rw [←eq,filterPrice_eq m] at low
  exact ⟨b,List.mem_filter.mpr ⟨hb,(cited_iff v w).mpr low⟩,(Mate.named_iff w.named p q).mpr eq.symm⟩

theorem windowRows_spec (cur : Copies M g) :
    Records ((Incidence.Plan.Interleaved.through (filterPrice A j) ((A j).instant hh K) M).toFinset)
      (windowRows E a g) := by
  intro p q
  rw [windowRows,List.mem_filter,cur.mirror p q,List.contains_iff_mem,
    stock.allCited_iff hj v,Incidence.Plan.Interleaved.through,
    Multiset.mem_toFinset,Multiset.mem_toFinset,Multiset.mem_filter]

theorem graph_spec (static : Records N.toFinset slab) (cur : Copies M g) :
    let F := N + Incidence.Plan.Interleaved.through (filterPrice A j) ((A j).instant hh K) M
    Records (F.toFinset ∩ TSPGap.edgeFinset (n+1)) (liveGraph E a slab g) := by
  intro F p q
  rw [liveGraph,List.mem_filter,List.mem_append,static p q,(stock.windowRows_spec hj v cur) p q]
  simp [F,TSPGap.edgeFinset,Fin.ext_iff]

theorem travel_iff (static : Records N.toFinset slab) (cur : Copies M g)
    (p q : Fin (n+1)) :
    (PathBoard.search (n+1) (liveGraph E a slab g) p.val).contains q.val = true ↔
      (RecursiveTSP.Pricing.support
        (N + Incidence.Plan.Interleaved.through (filterPrice A j) ((A j).instant hh K) M)).Reachable p q := by
  rw [PathBoard.search_spec inter_subset_right (stock.graph_spec hj v static cur)]
  have eq (H : RecursiveTSP.Pricing.Edges (n+1)) :
      edgeGraph (H.toFinset ∩ TSPGap.edgeFinset (n+1)) = RecursiveTSP.Pricing.support H := by
    ext i j
    simp [edgeGraph_adj,RecursiveTSP.Pricing.support,SimpleGraph.fromEdgeSet_adj,TSPGap.edgeFinset]
  rw [eq]

end Stock
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.travel_iff
