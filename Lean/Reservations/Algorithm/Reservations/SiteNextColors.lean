import Reservations.SiteNextTwo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Independently taking the largest bills per component

The bins are the upper Kruskal components at each level. Sort
sites by decreasing bill within each bin with ties broken by the
site index. Every rank is a simultaneous compatible selection.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
namespace Route
variable {e : Label (n+1)} {h τ : ℝ} {Z A : Piece (n+1)} {u v : Fin (n+1)}

variable (S : Finset (Fin L.m)) (F : Fin L.m → Piece (n+1)) (cost : Fin L.m → ℝ)

def key (L : d.Schedules hx) (F : Fin L.m → Piece (n+1)) (i : Fin L.m) :=
  ((L.site i).level,F i)

def priority (cost : Fin L.m → ℝ) (i : Fin L.m) : ℝ ×ₗ Fin L.m := toLex (-cost i,i)

def prior (L : d.Schedules hx) (S : Finset (Fin L.m)) (F : Fin L.m → Piece (n+1))
    (cost : Fin L.m → ℝ) (i : Fin L.m) :=
  S.filter fun j => key L F j = key L F i ∧ priority (L:=L) cost j < priority (L:=L) cost i

def color (L : d.Schedules hx) (S : Finset (Fin L.m)) (F : Fin L.m → Piece (n+1))
    (cost : Fin L.m → ℝ) (i : Fin L.m) := (prior L S F cost i).card

def rows (L : d.Schedules hx) (S : Finset (Fin L.m)) (F : Fin L.m → Piece (n+1))
    (cost : Fin L.m → ℝ) (j : ℕ) := S.filter fun i => color L S F cost i = j

def topRows (L : d.Schedules hx) (S : Finset (Fin L.m)) (F : Fin L.m → Piece (n+1))
    (cost : Fin L.m → ℝ) (k : ℕ) := S.filter fun i => color L S F cost i < k

variable {S F cost} {j : Fin L.m}

theorem color_lt (hi : i ∈ S) (same : key L F i = key L F j)
    (before : priority (L:=L) cost i < priority (L:=L) cost j) :
    color L S F cost i < color L S F cost j := by
  refine card_lt_card ⟨?_,?_⟩
  · intro l hl
    obtain ⟨hl,eq,lt⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl,eq.trans same,lt.trans before⟩
  intro reverse
  have hit : i ∈ prior L S F cost j := mem_filter.mpr ⟨hi,same,before⟩
  exact lt_irrefl _ (mem_filter.mp (reverse hit)).2.2

theorem row_compatible (hS : ∀ i ∈ S, Ready L i h (F i)) (a : ℕ) :
    Compatible L (rows L S F cost a) h F := by
  refine ⟨fun i hi => hS i (mem_filter.mp hi).1,?_⟩
  intro i hi j hj lt levels eq
  have same : key L F i = key L F j := Prod.ext levels eq
  obtain ⟨hi,r⟩ := mem_filter.mp hi
  obtain ⟨hj,s⟩ := mem_filter.mp hj
  rcases lt_trichotomy (priority (L:=L) cost i) (priority (L:=L) cost j) with p|p|p
  · exact (color_lt hi same p).ne (r.trans s.symm)
  · exact lt.ne (congrArg (fun z : ℝ ×ₗ Fin L.m => (ofLex z).2) p)
  exact (color_lt hj same.symm p).ne (s.trans r.symm)

theorem top_eq (S : Finset (Fin L.m)) (F : Fin L.m → Piece (n+1)) (cost : Fin L.m → ℝ) (k : ℕ) :
    topRows L S F cost k = (range k).biUnion (rows L S F cost) := by
  ext i
  simp only [topRows,rows,mem_biUnion,mem_range,mem_filter]
  constructor
  · exact fun h => ⟨_,h.2,h.1,rfl⟩
  rintro ⟨j,h,hi,rfl⟩
  exact ⟨hi,h⟩

theorem top_mem {k : ℕ} (hi : i ∈ S)
    (few : (S.filter fun j => key L F j = key L F i).card ≤ k) :
    i ∈ topRows L S F cost k := by
  refine mem_filter.mpr ⟨hi,lt_of_lt_of_le (card_lt_card ⟨?_,?_⟩) few⟩
  · intro j hj
    obtain ⟨hj,eq,_⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,eq⟩
  intro r
  exact lt_irrefl _ (mem_filter.mp (r (mem_filter.mpr ⟨hi,rfl⟩))).2.2

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.row_compatible
