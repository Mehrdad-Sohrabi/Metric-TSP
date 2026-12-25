import CloudBlockRouting
import CloudJointMarketTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compare the prices of the repair packets themselves. The algorithm
does not have to compute the proof's maximum bid or any shortfall. -/
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Route SimpleGraph Paths.Graphic Paths.Search Paper.Cable
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2400000
set_option maxRecDepth 8500

abbrev Quote := Slip × ℚ
abbrev quoteCode := encPair slipCode encRat

def lower (p : Quote × Quote) := decide (p.2.2 < p.1.2)

def buy (rows : List Quote) := Market.best lower rows (([],[]),0)

theorem buy_poly : ComputableInPolyTime buy (encList quoteCode) quoteCode :=
  Market.best_poly (rat_lt' (snd quoteCode quoteCode).snd' (fst quoteCode quoteCode).snd') _

theorem purchase {rows : List Quote} (h : rows ≠ []) :
    buy rows ∈ rows ∧ ∀ v ∈ rows, (buy rows).2 ≤ v.2 := by
  obtain ⟨p,hp,least⟩ := rows.toFinset.exists_min_image Prod.snd
    (by cases rows with
     | nil => exact (h rfl).elim
     | cons x xs => exact ⟨x,by simp⟩)
  have good : Market.unbeaten lower rows p = true := by
    rw [Market.unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff]
    exact fun q hq => mt of_decide_eq_true (not_lt.mpr (least q (List.mem_toFinset.mpr hq)))
  have mem : buy rows ∈ rows.filter (Market.unbeaten lower rows) := by
    have hit := List.mem_filter.mpr ⟨List.mem_toFinset.mp hp,good⟩
    unfold buy Market.best
    generalize rows.filter (Market.unbeaten lower rows) = L at hit ⊢
    cases L with
    | nil => simp at hit
    | cons b l => simp [List.getD_eq_getElem?_getD]
  obtain ⟨hq,ok⟩ := List.mem_filter.mp mem
  rw [Market.unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff] at ok
  exact ⟨hq,fun q hq => le_of_not_gt (fun lt => ok _ hq (decide_eq_true lt))⟩

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {D E : P.Alternative A G J} {u v : Quote}

def outlay (D : P.Alternative A G J) :=
  Charge c c x D.kit + cost (fun b => R.price * S.tracking b) D.keep

def budget (P : PriceRun S B) (J : Finset (Piece n)) :=
  ∑ i ∈ q.portion P.tree J, (c (P.labels i) + P.surchargeAt i)

theorem identity (D : P.Alternative A G J) :
    D.earned = budget P J - outlay D := by
  rw [budget,sum_add_distrib,PriceRun.Alternative.earned,PriceRun.credit,outlay]
  ring

structure Filed (D : P.Alternative A G J) (u : Quote) : Prop where
  codes : Codes D.kit u.1
  price : (u.2:ℝ) = outlay D

theorem Filed.earned (h : Filed D u) : D.earned = budget P J - (u.2:ℝ) := by
  rw [h.price,identity]

theorem Filed.dominates (h : Filed D u) (g : Filed E v) (low : u.2 ≤ v.2) :
    E.earned ≤ D.earned := by
  rw [h.earned,g.earned]
  exact sub_le_sub_left (by exact_mod_cast low) _

structure Standard (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) (u : Quote) : Prop where
  exists_choice : ∃ D : P.Alternative A G J, Filed D u ∧
    R.price*P.improved A G J ≤ D.earned ∧
    R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned ∧
    (¬(J ∩ A.edits G).Nonempty → D.ends = 0)

structure Extra (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) (rows : List Quote) : Prop where
  valid : ∀ w ∈ rows, ∃ D : P.Alternative A G J, Filed D w ∧ D.ends = 0
  quiet : ∀ w ∈ rows, ¬(J ∩ A.edits G).Nonempty

theorem Extra.add {s t : List Quote} (a : Extra P A G J s) (b : Extra P A G J t) :
    Extra P A G J (s ++ t) := by
  constructor <;> intro w hw
  · exact (List.mem_append.mp hw).elim (a.valid w) (b.valid w)
  exact (List.mem_append.mp hw).elim (a.quiet w) (b.quiet w)

end
end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.buy_poly
#print axioms Reservations.Paper.Basis.Retail.Filed.dominates
