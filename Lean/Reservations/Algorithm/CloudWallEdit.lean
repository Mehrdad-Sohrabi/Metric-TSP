import CloudWallCallsTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compute local old trees and edits with the original edge multiplicities. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
set_option maxHeartbeats 1350000
set_option maxRecDepth 11500
set_option quotPrecheck false

def enclosed (G : Rows) (U : Cell) (e : Index) :=
  G.contains e && Mate.localEdge (0,U,[]) e

def subTree (T G : Rows) (U : Cell) := T.filter (enclosed G U)
def original (a : Entry) (p : PinMenu) :=
  subTree p.1.1.1.1.2 a.2.2.1 p.1.2.2
def atChild (p : PinMenu) :=
  subTree p.1.1.1.1.2 (Mate.roads p.1.1 p.1.2) (treeJob p).2.2

def fresh (p : PinMenu) :=
  let Y := (Mate.grow p.1.1.1 p.1.1.2 (treeJob p)).2.2
  let base := atChild p
  base ++ keepBase Y (mirror base)

def lost (a : Entry) (p : PinMenu) := mirror (keepBase (original a p) (mirror (fresh p)))
def replaced (a : Entry) (p : PinMenu) := keepBase (fresh p) (mirror (original a p))

noncomputable section
open scoped Classical
variable {n : ℕ} {U : Cell} {T H : Labels (n+1)} {E G : Rows}

theorem enclosed_iff (records : Records H G) (u v : Fin (n+1)) :
    enclosed G U (u.val,v.val) = true ↔
      s(u,v) ∈ H ∩ insideEdges (members (n+1) U) := by
  simp only [enclosed,Bool.and_eq_true,List.contains_iff_mem,records u v,
    mem_inter,Mate.localEdge,Mate.remains,List.contains_nil,Bool.not_false,and_true,
    Bool.not_eq_true',←Bool.not_eq_true,decide_eq_true_eq,←Fin.ext_iff,mem_insideEdges,
    Sym2.mk_isDiag_iff,mem_members]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro m a ha
    rcases Sym2.mem_iff.mp ha with rfl|rfl
    · exact m.1
    exact m.2
  intro h
  exact ⟨h u (Sym2.mem_mk_left ..),h v (Sym2.mem_mk_right ..)⟩

theorem selectCopies {S : Labels (n+1)} {test : Index → Bool}
    (ok : ∀ u v : Fin (n+1), test (u.val,v.val) = true ↔ s(u,v) ∈ S)
    {F : Edges (n+1)} (base : Copies F E) :
    Copies (F.filter fun e => e ∈ S) (E.filter test) := by
  induction base with
  | nil => simp; exact .nil
  | @cons G L u v _ ih =>
    by_cases hit : s(u,v) ∈ S
    · have mem := (ok u v).mpr hit
      simpa [Multiset.filter_cons,List.filter_cons,mem,hit] using Copies.cons u v ih
    have miss := mt (ok u v).mp hit
    simpa [Multiset.filter_cons,List.filter_cons,miss,hit] using ih

theorem subTree_spec (tree : Copies T.val E) (records : Records H G) (U : Cell) :
    Copies ((T ∩ H) ∩ insideEdges (members (n+1) U)).val (subTree E G U) := by
  have eq : (T ∩ H) ∩ insideEdges (members (n+1) U) =
      T.filter fun e => e ∈ H ∩ insideEdges (members (n+1) U) := by
    ext e
    simp only [mem_inter,mem_filter,and_assoc]
  rw [eq,filter_val]
  exact selectCopies (enclosed_iff records) tree

theorem uniteCopies (tree : Copies T.val E) (other : Copies H.val G) :
    Copies (T ∪ H).val (E ++ keepBase G (mirror E)) := by
  have eq : (T ∪ H).val = T.val + (H \ T).val := by
    rw [← Finset.disjUnion_val (h:=disjoint_sdiff_self_right),disjUnion_eq_union]
    congr 1
    ext
    simp only [mem_union,mem_sdiff]
    tauto
  rw [eq]
  exact tree.append (remove_spec other tree.treeRecords)

variable {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {W : Realized L T} {J : Finset ℤ} {h : ℝ}
  {hh : h ∈ Set.Ioc 0 0.07204} {j : ℤ} {A : ∀ j, Board L j} {K : Piece (n+1)}
  {a : Entry} {p : PinMenu} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Y : ℤ → Piece (n+1) → Labels (n+1)}
local notation "ℱ" => family J A hh hc hT

theorem Leads.graph (v : Leads (A j) hh K a) :
    Records (L.lowPrefix (ceiling d j h)) a.2.2.1 := by
  obtain ⟨e,w,_⟩ := v
  exact w.graph

namespace Prepared
variable (w : Prepared W J A hh j K p)
include w

theorem original_spec (v : Leads (A j) hh K a) :
    Copies ((ℱ).old j K).val (original a p) := by
  have r := subTree_spec w.ok.tree v.graph p.1.2.2
  rw [w.desc.2] at r
  exact r

theorem child_spec : Copies ((ℱ).childTree j K).val (atChild p) := by
  have r := subTree_spec w.ok.tree (Mate.roads_spec w.ok w.desc) (treeJob p).2.2
  rw [w.treeJob_spec.2.2] at r
  exact r

theorem fresh_spec (new : Copies (Y j K).val (Mate.grow p.1.1.1 p.1.1.2 (treeJob p)).2.2) :
    Copies ((ℱ).newLabels Y j K).val (fresh p) :=
  uniteCopies w.child_spec new

theorem lost_spec (v : Leads (A j) hh K a)
    (new : Copies (Y j K).val (Mate.grow p.1.1.1 p.1.1.2 (treeJob p)).2.2) :
    Records ((ℱ).deleted Y j K) (lost a p) :=
  (remove_spec (w.original_spec v) (w.fresh_spec new).treeRecords).treeRecords

theorem replaced_spec (v : Leads (A j) hh K a)
    (new : Copies (Y j K).val (Mate.grow p.1.1.1 p.1.1.2 (treeJob p)).2.2) :
    Copies ((ℱ).added Y j K).val (replaced a p) :=
  remove_spec (w.fresh_spec new) (w.original_spec v).treeRecords
end Prepared
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Prepared.replaced_spec
#print axioms Reservations.Paper.Due.Prepared.lost_spec
