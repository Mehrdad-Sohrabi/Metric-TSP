import CloudWallCopies
import CloudWallChosenTime
import CloudFlexTotals
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Localize the complete contact table and its forest to a single contracted piece.
The cumulative sums are closed on the right, so every price tie is included. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
set_option quotPrecheck false

abbrev Zone := ℚ × Cell

def zone (a : Entry) : Zone := (a.1.1.1,a.2.1.2)
def belongs (n : ℕ) (z : Zone) (a : Entry) :=
  decide (a.1.1.1 = z.1) && equalCity n a.2.1.2 z.2

def area (n : ℕ) (E : List Entry) (z : Zone) := E.filter (belongs n z)
def spokes (n : ℕ) (E : List Entry) (z : Zone) :=
  (area n E z).filter (choose n E)

def fundedAt (r : ℚ) (a : Entry) := if a.1.2.1 ≤ r then a.2.2.2.2 else 0
def countedAt (r : ℚ) (a : Entry) : ℚ := if a.1.2.1 ≤ r then 1 else 0
def through (E : List Entry) (r : ℚ) := (E.map (fundedAt r)).sum
def degree (E : List Entry) (r : ℚ) := (E.map (countedAt r)).sum

def trigger (E F : List Entry) (loss : ℚ) (a : Entry) :=
  a.2.2.2.1 && decide (0.734 * degree F a.1.2.1 + loss < through E a.1.2.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {j k : ℤ} {A : ∀ j, Board L j} {e : Edge L} {a : Entry} {E : List Entry}
  {K : Piece (n+1)} {z : Zone} {r loss : ℚ}

def Describes (d : Bands c x) (j : ℤ) (K : Piece (n+1)) (z : Zone) : Prop :=
  (z.1:ℝ) = d.s j ∧ members (n+1) z.2 = K

theorem Fits.zone_spec (v : Fits (A j) hh e a) :
    Describes d j (part L (ceiling d j h) e.2) (zone a) := ⟨v.level,v.chamber⟩

theorem belongs_iff (w : Describes d j K z) (v : Fits (A k) hh e a) :
    belongs (n+1) z a = true ↔ k = j ∧ part L (ceiling d k h) e.2 = K := by
  rw [belongs,Bool.and_eq_true,decide_eq_true_eq,←Rat.cast_inj (α:=ℝ),v.level,w.1,
    d.strict_price.injective.eq_iff,equalCity_iff,v.chamber,w.2]

theorem Matches.ratSum {α β : Type}
    {R : List α} {S : Finset β} {P : α → β → Prop}
    (m : Matches R S P) {f : α → ℚ} {g : β → ℝ}
    (eq : ∀ a ∈ R, ∀ b ∈ S, P a b → (f a:ℝ) = g b) :
    ((R.map f).sum:ℝ) = ∑ b ∈ S, g b := by
  rw [Rat.cast_list_sum,List.map_map,←List.sum_toFinset _ m.nodup]
  exact m.sum eq

namespace Stock
variable (stock : Stock J A hh E) (hj : j ∈ J) (w : Describes d j K z)
include stock hj w
local notation "Q" => ((A j).data hh)
local notation "N" => ((A j).data hh).base
local notation "M" => area (n+1) E z
local notation "F" => spokes (n+1) E z

theorem area_match :
    Matches (M) ((A j).edges (ceiling d j h) K) (fun a e => Fits (A j) hh e a) := by
  refine ⟨?_,?_,?_,?_,stock.unique.of_map.filter _⟩
  · intro a ha
    obtain ⟨m,p⟩ := List.mem_filter.mp ha
    obtain ⟨k,_,e,v⟩ := stock.sound _ m
    obtain ⟨same,eq⟩ := (belongs_iff w v).mp p
    subst k
    exact ⟨e,mem_filter.mpr ⟨v.mem,eq⟩,v⟩
  · intro e he
    obtain ⟨m,eq⟩ := mem_filter.mp he
    obtain ⟨a,ha,v⟩ := stock.complete _ hj e m
    exact ⟨a,List.mem_filter.mpr ⟨ha,(belongs_iff w v).mpr ⟨rfl,eq⟩⟩,v⟩
  · exact fun _ _ _ _ _ _ v u => (v.unique u).2
  intro a ha b hb _ _ v u
  exact List.inj_on_of_nodup_map stock.unique (List.mem_filter.mp ha).1
    (List.mem_filter.mp hb).1 (v.ticket_eq.trans u.ticket_eq.symm)

theorem spokes_match :
    Matches (F) ((Q).forest.filter fun e => part L (ceiling d j h) e.2 = K)
      (fun a e => Fits (A j) hh e a) := by
  have eq : ((Q).forest.filter fun e => part L (ceiling d j h) e.2 = K) =
      ((A j).edges (ceiling d j h) K).filter (fun e => e ∈ (Q).forest) := by
    ext e
    rw [Board.edges,fibre,mem_filter,mem_filter,mem_filter]
    exact ⟨fun h => ⟨⟨(mem_filter.mp ((Q).ranked.sub h.1)).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [eq]
  exact (stock.area_match hj w).select _ _ (fun _ _ _ _ v => stock.choose_spec hj v)

theorem through_eq (r : ℚ) :
    (through (M) r:ℝ) = (N).through K (r:ℝ) := by
  refine ((stock.area_match hj w).ratSum (f:=fundedAt r)
    (g:=fun e => if (A j).premium e ≤ (r:ℝ) then (A j).amount e else 0) ?_).trans ?_
  · intro a _ e _ v
    simp only [fundedAt,←v.premium,←v.weight,Rat.cast_le,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero]
  rw [Network.through]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext e
  simp only [Board.edges,fibre,mem_filter]
  rfl

theorem degree_eq (r : ℚ) :
    (degree (F) r:ℝ) = (N).degreeAt K (r:ℝ) := by
  refine ((stock.spokes_match hj w).ratSum (f:=countedAt r)
    (g:=fun e => if (A j).premium e ≤ (r:ℝ) then 1 else 0) ?_).trans ?_
  · intro a _ e _ v
    simp only [countedAt,←v.premium,Rat.cast_le,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,Rat.cast_one]
  rw [Network.degreeAt]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext e
  simp only [Board.edges,fibre,mem_filter]
  rfl

theorem trigger_match (budget : (loss:ℝ) = (A j).loss (window d j hh) K) :
    Matches ((M).filter (trigger (M) (F) loss)) ((N).tickets K) (fun a e => Fits (A j) hh e a) := by
  let D (e : Edge L) := (A j).premium e < h ∧ (N).Due K ((A j).premium e)
  have eq : (N).tickets K = ((A j).edges (ceiling d j h) K).filter D := by
    ext e
    simp only [Network.tickets,Board.edges,fibre,mem_filter,and_assoc]
    rfl
  rw [eq]
  refine (stock.area_match hj w).select _ _ ?_
  intro a _ e _ v
  rw [trigger,Bool.and_eq_true,v.cheap,decide_eq_true_eq,←Rat.cast_lt (K:=ℝ),Rat.cast_add,
      Rat.cast_mul,stock.degree_eq hj w,stock.through_eq hj w,budget,v.premium]
  change (e ∈ (A j).P.contacts.filter (fun f => (A j).premium f < h) ∧ _) ↔ _
  rw [mem_filter,and_iff_right v.mem]
  unfold D Network.Due
  norm_num
  intro _; rfl
end Stock
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.trigger_match
