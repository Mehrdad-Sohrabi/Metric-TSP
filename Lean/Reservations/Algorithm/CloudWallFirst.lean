import CloudWallWindow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pick exactly one contact to announce each call, even at a repeated premium.
The mathematical order on candidates refines the stated first-price rule. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000
set_option quotPrecheck false

def openCall (M F : List Entry) (loss : ℚ) (a : Entry) :=
  let t := trigger M F loss
  t a && ((M.filter t).filter (ahead a)).isEmpty

def announce (n : ℕ) (E : List Entry) (z : Zone) (loss : ℚ) (a : Entry) :=
  openCall (area n E z) (spokes n E z) loss a

def clients (n : ℕ) (E : List Entry) (z : Zone) := (area n E z).map fun a => a.2.1.1

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {j k : ℤ} {A : ∀ j, Board L j} {e f : Edge L} {a : Entry} {E : List Entry}
  {K : Piece (n+1)} {z : Zone} {r loss : ℚ}

def Announces (B : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece (n+1)) (e : Edge L) :=
  e ∈ (B.data hh).base.tickets K ∧
  ∀ f ∈ (B.data hh).base.tickets K, (B.data hh).order e ≤ (B.data hh).order f

local notation "Q" => ((A j).data hh)
local notation "N" => ((A j).data hh).base

theorem Announces.below (v : Announces (A j) hh K e) : e ∈ (Q).below := by
  have m := v.1
  simp only [Network.tickets,mem_filter] at m
  exact mem_filter.mpr ⟨m.1,m.2.2.1⟩

theorem Announces.part (v : Announces (A j) hh K e) :
    part L (ceiling d j h) e.2 = K := by
  have m := v.1
  simp only [Network.tickets,mem_filter] at m
  exact m.2.1

theorem Announces.unique (v : Announces (A j) hh K e) (u : Announces (A j) hh K f) : e = f :=
  (A j).order_injective hh v.below u.below (le_antisymm (v.2 f u.1) (u.2 e v.1))

theorem Announces.due (v : Announces (A j) hh K e) : K ∈ (A j).due hh := by
  have m : e ∈ (A j).P.contacts := (mem_filter.mp v.below).1
  exact mem_filter.mpr ⟨mem_image.mpr ⟨e,m,v.part⟩,⟨e,v.1⟩⟩

theorem Announces.time (v : Announces (A j) hh K e) :
    (A j).premium e = (A j).instant hh K := by
  have ne : ((N).tickets K).Nonempty := ⟨_,v.1⟩
  rw [Board.instant,Network.first,dite_eq_left ne]
  refine le_antisymm (le_inf' _ _ ?_) (inf'_le _ v.1)
  intro f hf
  have p := v.2 f hf
  rw [ContactData.order,ContactData.order,Prod.Lex.le_iff] at p
  exact p.elim le_of_lt (fun u => u.1.le)

theorem announce_exists (call : K ∈ (A j).due hh) :
    ∃ e, Announces (A j) hh K e := by
  obtain ⟨e,he,eq⟩ := exists_min_image _ (Q).order (mem_filter.mp call).2
  exact ⟨e,he,eq⟩

namespace Stock
variable (stock : Stock J A hh E) (hj : j ∈ J) (w : Describes d j K z)
include stock hj w
local notation "M" => area (n+1) E z
local notation "F" => spokes (n+1) E z

theorem clients_eq :
    reads (n+1) (clients (n+1) E z) = (A j).children (ceiling d j h) K := by
  ext V
  rw [reads_iff,Board.children,mem_image]
  constructor
  · rintro ⟨U,m,rfl⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,he,v⟩ := (stock.area_match hj w).sound a ha
    exact ⟨e,he,v.child.symm⟩
  rintro ⟨e,m,rfl⟩
  obtain ⟨a,ha,v⟩ := (stock.area_match hj w).complete _ m
  exact ⟨_,List.mem_map_of_mem ha,v.child⟩

theorem announce_iff (budget : (loss:ℝ) = (A j).loss (window d j hh) K)
    (m : a ∈ E) (v : Fits (A j) hh e a) (atK : part L (ceiling d j h) e.2 = K) :
    announce (n+1) E z loss a = true ↔ Announces (A j) hh K e := by
  have t := stock.trigger_match hj w budget
  have localA : a ∈ (M) := List.mem_filter.mpr ⟨m,(belongs_iff w v).mpr ⟨rfl,atK⟩⟩
  simp only [announce,openCall,Bool.and_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · rintro ⟨on,first⟩
    obtain ⟨f,hf,u⟩ := t.sound _ (List.mem_filter.mpr ⟨localA,on⟩)
    have eq := (Fits.unique v u).2
    subst f
    refine ⟨hf,?_⟩
    intro b hb
    obtain ⟨r,hr,x⟩ := t.complete _ hb
    exact le_of_not_gt fun h => first _ hr ((ahead_iff v x).mpr h)
  intro start
  obtain ⟨r,hr,x⟩ := t.complete _ start.1
  have eq := List.inj_on_of_nodup_map stock.unique
    (List.mem_filter.mp (List.mem_filter.mp hr).1).1 m (x.ticket_eq.trans v.ticket_eq.symm)
  subst r
  refine ⟨(List.mem_filter.mp hr).2,?_⟩
  intro b hb lt
  obtain ⟨f,hf,u⟩ := t.sound _ hb
  exact (start.2 f hf).not_gt ((ahead_iff v u).mp lt)

end Stock
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.announce_iff
#print axioms Reservations.Paper.Due.Announces.time
