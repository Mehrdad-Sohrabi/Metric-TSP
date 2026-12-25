import CloudJointSheets
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Turning an arbitrary list of selected site numbers into a batch

The same scheduled sheets are used at all sites. Repeated or permuted
site numbers in the selection have no effect. The event order is the
reverse of the original site order, and the ordinary labels are used
in the complementary order. -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
set_option maxHeartbeats 1520000
set_option maxRecDepth 11100

abbrev Layout := (Vectors × Rows) × List ℕ × List Sheet

def initial (x : Layout) : KitData :=
  (x.1.1,x.1.2,book x.1.1 x.2.1 (x.2.2.map Prod.fst))

def tagged (K : List ℕ) (r : Sheet) := K.contains r.1.1.1.1
def active (x : Layout) : List Sheet := (x.2.2.filter (tagged x.2.1)).reverse

def panel (h : ℚ) (s : KitData) (a : Sheet) (j : ℕ) : Pins.Occupied :=
  (port s.1 a j,strip h s a.1)

def indexed {α : Type} (f : Sheet → ℕ → α) (ls : List Sheet) : List α :=
  (List.range ls.length).map fun j => f (ls.getD j default) j

def placeRows (h : ℚ) (x : Layout) : Pins.Bundle :=
  let s := initial x
  ((s.1,root s,items s.1 s.2.2,tickets s.2.2),mirror s.2.1,
    indexed (panel h s) (active x))

noncomputable section
open scoped Classical
variable {n m : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i : Fin L.m}
  {b : Layout}

structure Recorded (W : Realized L T) (code : ℤ ↪ ℕ) (S : Finset (Fin L.m))
    (b : Layout) : Prop where
  count : b.1.1.1 = n+1
  cost : edgeVec (n+1) b.1.1.2.1 = c
  mass : edgeVec (n+1) b.1.1.2.2 = x
  tree : Copies T.val b.1.2
  selected : ∀ j : Fin L.m, j.val ∈ b.2.1 ↔ j ∈ S
  listed : ∃ a : Fin L.m → Sheet, b.2.2 = (List.finRange L.m).map a ∧
    ∀ j, SheetAt W code j (a j)

theorem indexed_eq {α : Type} (f : Sheet → ℕ → α) (a : Fin m → Sheet) :
    indexed f ((List.finRange m).map a) =
      (List.finRange m).map (fun j => f (a j) j.val) := by
  apply List.ext_getElem
  · simp [indexed]
  intro j hj hk
  have small : j < m := by simpa using hk
  simp [indexed,List.getD_eq_getElem?_getD,small]

theorem selected_indices {A : Finset (Fin m)} {p : Fin m → Bool}
    (hp : ∀ i, p i = true ↔ i ∈ A) :
    (List.finRange m).filter p = (List.finRange A.card).map (A.orderEmbOfFin rfl) := by
  apply List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_finRange m).filter p)
  · exact (List.pairwise_lt_finRange _).map _ (fun _ _ h => (A.orderEmbOfFin rfl).strictMono h)
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,hp,List.mem_map]
  constructor
  · intro hi
    obtain ⟨j,hj⟩ : ∃ j, A.orderEmbOfFin rfl j = i := (A.range_orderEmbOfFin rfl).ge hi
    exact ⟨j,hj⟩
  rintro ⟨j,rfl⟩
  exact A.orderEmbOfFin_mem rfl j

theorem Recorded.initial_spec (ok : Recorded W code S b) : TreeAt W code S (initial b) := by
  obtain ⟨a,eq,data⟩ := ok.listed
  have samples : Listing W code (b.2.2.map Prod.fst) :=
    ⟨fun i => (a i).1,by rw [eq,List.map_map];rfl,fun i => (data i).1⟩
  exact ⟨ok.count,ok.cost,ok.mass,ok.tree,samples.book ok.selected ok.count ok.cost⟩

theorem Recorded.active_spec {B : Batch W} (ok : Recorded W code B.sites b) :
    ∃ a : Fin B.sites.card → Sheet, active b = (List.finRange B.sites.card).map a ∧
      ∀ j, SheetAt W code (B.pick j) (a j) := by
  obtain ⟨a,eq,data⟩ := ok.listed
  have sel : ∀ i, (tagged b.2.1 ∘ a) i = true ↔ i ∈ B.sites := by
    intro i
    simp only [Function.comp_apply,tagged,List.contains_iff_mem,(data i).1.rank,ok.selected]
  refine ⟨fun j => a (B.pick j),?_,fun j => data _⟩
  rw [active,eq,List.filter_map,selected_indices sel,←List.map_reverse,←List.map_reverse,
    List.finRange_reverse,List.map_map,List.map_map]
  rfl

theorem Recorded.ready {B : Batch W} (ok : Recorded W code B.sites b)
    (hT : Bands.Greedy L.priorityKey T) (h : ℚ) :
    ∃ p, Pins.Data B code (h:ℝ) ∅ (placeRows h b) p ∧ Records T (placeRows h b).2.1 := by
  have recs := ok.initial_spec
  obtain ⟨a,eq,data⟩ := ok.active_spec (B:=B)
  obtain ⟨ordinary,tags⟩ := recs.rows.bridge B recs.count recs.cost recs.mass
  refine ⟨fun j => panel h (initial b) (a j) j.val,?_,ok.tree.treeRecords⟩
  refine ⟨recs.count,recs.cost,recs.root_spec,ordinary,tags,?_,?_,?_⟩
  · simp only [placeRows,eq,indexed_eq]
  · exact fun j => port_spec recs (data j)
  exact fun j => recs.strip_spec hT (data j).1 h

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Recorded.ready
