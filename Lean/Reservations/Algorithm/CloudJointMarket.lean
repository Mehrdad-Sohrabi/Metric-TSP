import Reservations.CloudJointShop
import CloudJointParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact winner and price decisions for quotient purchases

There is one row per quotient class. Each row gives the class mask and
two offers, one per member. A member's offer gives its mask, the
rational score and the edge quotes. For equal scores, maximize the
pair of membership masks lexicographically. For equal costs, maximize
the symmetric edge index. These are the same ties as in Listing. -/
namespace Reservations.Paper.Cable.Market
open Assembly.Discount.Cutoff.Quotient.Listing
open RecursiveTSP RecursiveTSP.Price Paths.Graphic TSPGap
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

abbrev Mask := List Bool
abbrev Quote := ℚ × Flex.Index
abbrev Quotes := List Quote
abbrev Offer := Mask × ℚ × Quotes
abbrev Line := Mask × Offer × Offer
abbrev Book := List Line
abbrev Sale := Mask × Mask × Mask × Flex.Index × Flex.Index × Rows

def unbeaten {α : Type} (better : α × α → Bool) (S : List α) (q : α) :=
  (S.filter fun r => better (q,r)).isEmpty

def best {α : Type} (better : α × α → Bool) (S : List α) (fallback : α) :=
  (S.filter (unbeaten better S)).getD 0 fallback

def cheaper (q : Quote × Quote) : Bool :=
  decide (q.2.1 < q.1.1) ||
    (decide (q.1.1 = q.2.1) && decide (tie q.1.2 < tie q.2.2))

def low (Q : Quotes) : Flex.Index := (best cheaper Q (0,(0,0))).2

def higher (p : Mask × Mask) : Bool := !(decide (p.2 ≤ p.1))

def wins (p : Line × Line) : Bool :=
  decide (p.1.2.1.2.1 < p.2.2.1.2.1) ||
    (decide (p.1.2.1.2.1 = p.2.2.1.2.1) &&
    (higher (p.1.2.1.1,p.2.2.1.1) ||
    (decide (p.1.2.1.1 = p.2.2.1.1) && higher (p.1.1,p.2.1))))

def eligible (r : Line) := !r.2.1.2.2.isEmpty && !r.2.2.2.2.isEmpty

def menu (B : Book) : Book :=
  (B.filter eligible).flatMap fun r => [r,(r.1,r.2.2,r.2.1)]

def pick (B : Book) : Line :=
  best wins (menu B) ([], ([],0,[]), ([],0,[]))

def other (r : Line) := low (r.2.1.2.2 ++ r.2.2.2.2)

def supplement (B : Book) (r : Line) :=
  (B.filter fun z => !decide (z.1 = r.1)).map other

def buy (B : Book) : Sale :=
  let r := pick B
  (r.2.1.1,r.2.2.1,r.1,low r.2.2.2.2,low r.2.1.2.2,supplement B r)

structure Represents {α β : Type} (R : α → β → Prop) (S : Finset α) (rows : List β) : Prop where
  valid : ∀ r ∈ rows, ∃ a ∈ S, R a r
  complete : ∀ a ∈ S, ∃ r ∈ rows, R a r

variable {α β γ δ : Type} [LinearOrder γ] [LinearOrder δ]
  {R : α → β → Prop} {S : Finset α} {rows : List β}
  {better : β × β → Bool} {value : α → γ} {key : α → δ}

theorem best_spec (table : Represents R S rows) (live : S.Nonempty)
    (inj : Function.Injective key)
    (cmp : ∀ x p y q, R x p → R y q →
      (better (p,q) = true ↔ toLex (value x,key x) < toLex (value y,key y)))
    (fallback : α) (default : β) :
    R (winner value key inj S fallback) (best better rows default) := by
  let _ := order value key inj
  let a := S.max' live
  have ha : a ∈ S := S.max'_mem live
  obtain ⟨p,hp,hap⟩ := table.complete _ ha
  have good : unbeaten better rows p = true := by
    rw [unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff]
    intro q hq
    obtain ⟨y,hy,hyq⟩ := table.valid _ hq
    have no : ¬ a < y := not_lt_of_ge (S.le_max' _ hy)
    exact mt (cmp _ _ _ _ hap hyq).mp no
  have mem : best better rows default ∈ rows.filter (unbeaten better rows) := by
    have hit := List.mem_filter.mpr ⟨hp,good⟩
    unfold best
    generalize rows.filter (unbeaten better rows) = L at hit ⊢
    cases L with
    | nil => simp at hit
    | cons b l => simp [List.getD_eq_getElem?_getD]
  obtain ⟨hq,ok⟩ := List.mem_filter.mp mem
  obtain ⟨b,hb,hbq⟩ := table.valid _ hq
  have le : a ≤ b := by
    by_contra! lt
    have bad := (cmp _ _ _ _ hbq hap).mpr lt
    rw [unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff] at ok
    exact ok _ hp bad
  have eq : a = b := le.antisymm (S.le_max' _ hb)
  rw [winner,dite_eq_left live]
  change R a _
  rw [eq]
  exact hbq

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.best_spec
