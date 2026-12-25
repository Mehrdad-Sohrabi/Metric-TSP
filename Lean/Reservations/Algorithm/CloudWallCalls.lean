import CloudWallPinned
import CloudJointMateLossTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each due piece has exactly one representative entry and an executable pinned menu. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
set_option maxHeartbeats 1450000
set_option maxRecDepth 11500
set_option quotPrecheck false

def markCall (b : Trial) (E : List Entry) (a : Entry) :=
  let n := b.1.1.1.1
  let z := zone a
  announce n E z (Mate.loss b z (clients n E z)) a

def calls (b : Trial) (E : List Entry) := E.filter (markCall b E)
def service (b : Trial) (E : List Entry) (a : Entry) := menu b E (zone a) a.1.2.1

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204} {j k : ℤ}
  {A : ∀ j, Board L j} {K V : Piece (n+1)} {a : Entry} {e : Edge L}
  {E : List Entry} {b : Trial} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}

def Leads (B : Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (K : Piece (n+1)) (a : Entry) :=
  ∃ e, Fits B hh e a ∧ Announces B hh K e

theorem Leads.desc (v : Leads (A j) hh K a) : Describes d j K (zone a) := by
  obtain ⟨e,u,w⟩ := v
  exact ⟨u.level,u.chamber.trans w.part⟩

theorem Leads.time (v : Leads (A j) hh K a) : (a.1.2.1:ℝ) = (A j).instant hh K := by
  obtain ⟨e,u,w⟩ := v
  exact u.premium.trans w.time

theorem Leads.due (v : Leads (A j) hh K a) : K ∈ (A j).due hh := by
  obtain ⟨e,_,w⟩ := v
  exact w.due

theorem Leads.unique (v : Leads (A j) hh K a) (w : Leads (A k) hh V a) : j = k ∧ K = V :=
  ⟨d.strict_price.injective (v.desc.1.symm.trans w.desc.1),v.desc.2.symm.trans w.desc.2⟩

theorem Leads.same_ticket {a' : Entry} (v : Leads (A j) hh K a) (w : Leads (A j) hh K a') :
    ticket (n+1) a = ticket (n+1) a' := by
  obtain ⟨e,v,x⟩ := v
  obtain ⟨f,w,y⟩ := w
  have eq := x.unique y
  subst f
  exact v.ticket_eq.trans w.ticket_eq.symm

local notation "ℱ" => family J A hh hc hT

def Assigned (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (a : Entry)
    (z : (family J A hh hc hT).Index) :=
  Leads (A z.1.val) hh z.2.val a

namespace Stock
variable (stock : Stock J A hh E) (ok : OldRows.Good W b.1) (sim : Simulates d J h b.2)
include stock ok sim

theorem markCall_iff (hj : j ∈ J) (m : a ∈ E) (v : Fits (A j) hh e a) :
    markCall b E a = true ↔ Announces (A j) hh (part L (ceiling d j h) e.2) e := by
  have present : part L (ceiling d j h) e.2 ∈ (A j).pieces (ceiling d j h) :=
    mem_image_of_mem _ v.mem
  have loss := Mate.loss_spec ok sim hj v.zone_spec present hh (stock.clients_eq hj v.zone_spec)
  simp only [markCall,ok.count]
  exact stock.announce_iff hj v.zone_spec loss m v rfl

theorem prepared (hj : j ∈ J) (v : Leads (A j) hh K a) :
    Prepared W J A hh j K (service b E a) :=
  stock.menu_spec ok sim hj v.desc v.due v.time

theorem calls_match (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) :
    Matches (calls b E) (univ : Finset (family J A hh hc hT).Index)
      (Assigned J A hh hc hT) := by
  refine ⟨?_,?_,?_,?_,stock.unique.of_map.filter _⟩
  · intro a ha
    obtain ⟨m,x⟩ := List.mem_filter.mp ha
    obtain ⟨j,hj,e,v⟩ := stock.sound _ m
    have lead := (stock.markCall_iff ok sim hj m v).mp x
    have p := lead.due
    rw [←selects J A hh hc hT j] at p
    exact ⟨⟨⟨j,hj⟩,⟨_,p⟩⟩,mem_univ _,e,v,lead⟩
  · rintro ⟨⟨j,hj⟩,⟨K,hK⟩⟩ _
    change K ∈ (family J A hh hc hT).pieces j at hK
    rw [selects] at hK
    obtain ⟨e,w⟩ := announce_exists hK
    obtain ⟨a,m,v⟩ := stock.complete _ hj e (mem_filter.mp w.below).1
    have on := (stock.markCall_iff ok sim hj m v).mpr (by rw [w.part];exact w)
    exact ⟨a,List.mem_filter.mpr ⟨m,on⟩,e,v,w⟩
  · rintro a _ ⟨j,K⟩ _ ⟨k,V⟩ _ v u
    obtain ⟨hj,hk⟩ := Leads.unique v u
    have eq : j = k := Subtype.ext hj
    subst k
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hk))
  intro a ha a' ha' z _ v u
  exact List.inj_on_of_nodup_map stock.unique (List.mem_filter.mp ha).1
    (List.mem_filter.mp ha').1 (Leads.same_ticket v u)
end Stock
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.calls_match
