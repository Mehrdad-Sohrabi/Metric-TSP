import CloudWallFirstTime
import CloudJointMateGood
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover the physical row at the first due price and test the exceptional
single-anchor case as well as the usual unused-child case. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open Incidence.Plan.Interleaved
set_option maxHeartbeats 1500000
set_option maxRecDepth 11500
set_option quotPrecheck false

abbrev PinMenu := (Trial × Zone) × List Entry × List Entry
def timely (r : ℚ) (e : Entry) := decide (e.1.2.1 ≤ r)
def menu (b : Trial) (E : List Entry) (z : Zone) (r : ℚ) : PinMenu :=
  let n := b.1.1.1.1
  ((b,z),(area n E z).filter (timely r),(spokes n E z).filter (timely r))
def shares (n : ℕ) (a b : Entry) := equalCity n a.2.1.1 b.2.1.1
def distinctChild (n : ℕ) (a b : Entry) := !(shares n a b)
def unclaimed (p : PinMenu) (a : Entry) :=
  (p.2.2.filter (shares p.1.1.1.1.1.1 a)).isEmpty
def hasOther (p : PinMenu) (a : Entry) :=
  !(p.2.1.filter (distinctChild p.1.1.1.1.1.1 a)).isEmpty

def canPin (p : PinMenu) (a : Entry) :=
  Mate.good p.1.1 p.1.2 a.2.1.1 &&
    (unclaimed p a || (decide (p.2.2.length = 1) && hasOther p a))
def eligiblePins (p : PinMenu) := p.2.1.filter (canPin p)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204} {j : ℤ}
  {A : ∀ j, Board L j} {e f : Edge L} {a a' : Entry} {E : List Entry}
  {K : Piece (n+1)} {z : Zone} {r : ℚ} {b : Trial} {p : PinMenu}

theorem Matches.length_eq {α β : Type} {R : List α} {S : Finset β} {P : α → β → Prop}
    (m : Matches R S P) : R.length = S.card := by
  have h := m.sum (f:=fun _ => (1:ℕ)) (g:=fun _ => 1) (fun _ _ _ _ _ => rfl)
  simpa [List.toFinset_card_of_nodup m.nodup] using h

structure Prepared (W : Realized L T) (J : Finset ℤ) (A : ∀ j, Board L j)
    (hh : h ∈ Set.Ioc 0 0.07204) (j : ℤ) (K : Piece (n+1)) (p : PinMenu) : Prop where
  ok : OldRows.Good W p.1.1.1
  sim : Simulates d J h p.1.1.2
  included : j ∈ J
  desc : Describes d j K p.1.2
  call : K ∈ (A j).due hh
  labels : Matches p.2.1 ((A j).available hh K) (fun a e => Fits (A j) hh e a)
  trees : Matches p.2.2 ((A j).kept hh K) (fun a e => Fits (A j) hh e a)

theorem Stock.menu_spec (stock : Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Simulates d J h b.2) (hj : j ∈ J) (w : Describes d j K z)
    (call : K ∈ (A j).due hh) (time : (r:ℝ) = (A j).instant hh K) :
    Prepared W J A hh j K (menu b E z r) := by
  refine ⟨ok,sim,hj,w,call,?_,?_⟩
  · dsimp only [menu]
    rw [ok.count]
    refine (stock.area_match hj w).select _ _ ?_
    intro a _ e _ v
    rw [timely,decide_eq_true_eq,←Rat.cast_le (K:=ℝ),v.premium,time]
  dsimp only [menu]
  rw [ok.count]
  refine (stock.spokes_match hj w).select _ _ ?_
  intro a _ e _ v
  rw [timely,decide_eq_true_eq,←Rat.cast_le (K:=ℝ),v.premium,time]

theorem shares_iff (u : Fits (A j) hh e a) (v : Fits (A j) hh f a') :
    shares (n+1) a a' = true ↔
      (A j).mark ((A j).label e) = (A j).mark ((A j).label f) := by
  rw [shares,equalCity_iff,u.child,v.child,(A j).mark_eq u.mem v.mem]

namespace Prepared
variable (w : Prepared W J A hh j K p)
include w
local notation "R" => Board.physical w.call
local notation "B" => (A j)

theorem unclaimed_iff (v : Fits (A j) hh e a) :
    unclaimed p a = true ↔
      (∀ i, (R).contact ((B).label e) ≠ (R).contact ((R).tree i)) := by
  rw [unclaimed,w.ok.count,List.isEmpty_iff,List.filter_eq_nil_iff]
  constructor
  · intro clear i
    let f := ((B).kept hh K).equivFin.symm i
    obtain ⟨a',ha,u⟩ := w.trees.complete f.val f.property
    exact fun eq => clear a' ha ((shares_iff v u).mpr eq)
  intro away a' ha same
  obtain ⟨f,hf,u⟩ := w.trees.sound _ ha
  obtain ⟨i,eq⟩ := Board.pin_anchor w.call hf
  apply away i
  rw [eq]
  exact (shares_iff v u).mp same

theorem other_iff (v : Fits (A j) hh e a) :
    hasOther p a = true ↔
      ∃ f ∈ (R).spokes, (R).contact f ≠ (R).contact ((B).label e) := by
  rw [hasOther,w.ok.count,Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff]
  push Not
  constructor
  · rintro ⟨a',ha,ne⟩
    obtain ⟨f,hf,u⟩ := w.labels.sound _ ha
    rw [distinctChild,Bool.not_eq_true',←Bool.not_eq_true,shares_iff v u] at ne
    exact ⟨_,mem_image_of_mem (B).label hf,Ne.symm ne⟩
  rintro ⟨f,hf,ne⟩
  obtain ⟨g,hg,rfl⟩ := Board.decode (A:=A j) (hh:=hh) (K:=K) hf
  obtain ⟨a',ha,u⟩ := w.labels.complete _ hg
  refine ⟨a',ha,?_⟩
  rw [distinctChild,Bool.not_eq_true',←Bool.not_eq_true,shares_iff v u]
  exact Ne.symm ne

theorem canPin_iff (v : Fits (A j) hh e a) (he : e ∈ (B).available hh K) :
    canPin p a = true ↔ (B).label e ∈ (R).pinCandidates := by
  have child : members (n+1) a.2.1.1 ∈ (B).children (ceiling d j h) K := by
    rw [v.child]
    exact mem_image_of_mem _ (mem_filter.mp he).1
  have mem : (B).label e ∈ (R).spokes := mem_image_of_mem _ he
  rw [canPin,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Mate.good_spec w.ok w.sim w.included w.desc (Board.at_piece w.call) hh child,
    w.unclaimed_iff v,w.other_iff v,decide_eq_true_eq,w.trees.length_eq,
    SpokeRow.pinCandidates,mem_filter,and_iff_right mem]
  have eq : vertex d j ((R).contact ((B).label e)) = e.2 := (B).mark_label v.mem
  have g : (R).good ((R).contact ((B).label e)) ↔
      ((Board.at_location w.call).chart (window d j hh)).Good (members (n+1) a.2.1.1) := by
    change ((Board.at_location w.call).chart (window d j hh)).Good
      (vertex d j ((R).contact ((B).label e))) ↔ _
    rw [eq,v.child]
  rw [g]
  rfl
end Prepared
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Prepared.canPin_iff
