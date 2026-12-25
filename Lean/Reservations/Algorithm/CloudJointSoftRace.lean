import CloudJointSoftCenter
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Selecting the least total outlay including endpoint charges

The stored quote still shows the true price of the package. Its
adjusted price is used only for the comparison across bypasses. -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

abbrev Candidate := Retail.Quote × ℚ

def oddFee (E : Rows) (u : Cell) : ℚ := if Cable.odd u E then 1 else 0

def charge (z : Tender) (E : Rows) (w : Basis.Bypass.Choice) :=
  z.1.1.1.2 * Column.B * (oddFee E w.1.2.1 + oddFee E w.1.2.2)

def row (z : Tender) (K : Cells) (T : List Row) (E : Rows) (u : Cell)
    (w : Basis.Bypass.Choice) (L : List Ribbon.Item) : Candidate :=
  let bid := bypass z K T u w L
  (bid,bid.2 + charge z E w)

def better (v : Candidate × Candidate) := decide (v.2.2 < v.1.2)

def take (v : List Candidate) : Candidate := Cable.Market.best better v ((([],[]),0),0)

open scoped Classical
theorem least {v : List Candidate} (h : v ≠ []) :
    take v ∈ v ∧ ∀ b ∈ v, (take v).2 ≤ b.2 := by
  obtain ⟨p,hp,low⟩ := v.toFinset.exists_min_image Prod.snd
    (by cases v with
     | nil => exact (h rfl).elim
     | cons x xs => exact ⟨x,by simp⟩)
  have good : Cable.Market.unbeaten better v p = true := by
    rw [Cable.Market.unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff]
    exact fun q hq => mt of_decide_eq_true (not_lt.mpr (low q (List.mem_toFinset.mpr hq)))
  have mem : take v ∈ v.filter (Cable.Market.unbeaten better v) := by
    have hit := List.mem_filter.mpr ⟨List.mem_toFinset.mp hp,good⟩
    unfold take Cable.Market.best
    generalize v.filter (Cable.Market.unbeaten better v) = L at hit ⊢
    cases L with
    | nil => simp at hit
    | cons b l => simp [List.getD_eq_getElem?_getD]
  obtain ⟨hq,ok⟩ := List.mem_filter.mp mem
  rw [Cable.Market.unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff] at ok
  exact ⟨hq,fun q hq => le_of_not_gt (fun lt => ok _ hq (decide_eq_true lt))⟩

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {u : Cell} {K F : Cells} {H : Labels q.final.card} {J : Finset (Piece n)}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {L : List Ribbon.Item} {T : List Row} {U V p t : Piece n}
    {e : Label q.final.card} {r : Row}
local notation "M" => members n

open PriceRun
variable {E : Rows} {w : Basis.Bypass.Choice}

theorem oddFee_eq (copy : Copies G E) (u : Cell) :
    (oddFee E u : ℝ) = EditJump.oddEnd G (M u) := by
  have side : Side (M u) u := fun _ => mem_members.symm
  by_cases h : Even (crossings (M u) G) <;>
    simp [oddFee,copy.odd_eq side,h,EditJump.oddEnd]

theorem charge_eq (h : Info S z.1 z.2 σ) (copy : Copies G E)
    {y : q.EditJump (q.portion P.tree J) J (members n u)}
    (ha : M w.1.2.1 = y.route.a) (hb : M w.1.2.2 = y.route.b) :
    (charge z E w : ℝ) = R.price * (Column.B:ℝ) * y.oddEnds G := by
  rw [charge,Rat.cast_mul,Rat.cast_mul,Rat.cast_add,h.status.level,oddFee_eq copy,oddFee_eq copy,
    ha,hb,EditJump.oddEnds]

theorem row_price (h : Info S z.1 z.2 σ) (copy : Copies G E)
    {y : q.EditJump (q.portion P.tree J) J (members n u)}
    (ha : M w.1.2.1 = y.route.a) (hb : M w.1.2.2 = y.route.b)
    {D : P.Decision A G J}
    (file : Retail.Filed (Alternative.ofDecision D) (bypass z K T u w L)) :
    Retail.budget P J - ((row z K T E u w L).2:ℝ) =
      D.earned - R.price * (Column.B:ℝ) * y.oddEnds G := by
  rw [row,Rat.cast_add,charge_eq h copy ha hb,← sub_sub,←file.earned]
  rfl

theorem exists_choice (list : List Basis.Bypass.Choice)
    (ok : Basis.Bypass.Listed q (q.portion P.tree J) J (M u) list)
    (hj : J ∈ q.cyclic) (hu : M u ∈ J ∩ A.edits G) : list ≠ [] := by
  obtain ⟨_,_,_,p,t,a⟩ := A.edited_test G (mem_filter.mp hj).1 hu
  obtain ⟨y⟩ := q.min_jump hj (P.atTree (mem_filter.mp hj).1) a
  obtain ⟨_,hit,_⟩ := ok.complete p t a y
  exact List.ne_nil_of_mem hit

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.least
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.row_price
