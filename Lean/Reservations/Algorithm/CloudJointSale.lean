import CloudJointOffers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering the prescribed purchase, including all side labels

The output contains one extra link for each nonprincipal class.
The side-count equation in Purchase shows that these links represent
the full multiset of the purchased extras, without duplicates. -/
namespace Reservations.Paper.Cable.Market
open Assembly.Discount.Cutoff.Quotient.Listing
open Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic TSPGap
set_option maxHeartbeats 330000
set_option maxRecDepth 8800

attribute [local irreducible] winner cheapest best low

variable {n : ℕ} {T : Table n ℚ ℚ} {B : Book}
    {l : List (Piece n)} {encode : Piece n → Line}

theorem named_map (l : List (Piece n)) (f : Piece n → Label n) (g : Piece n → Flex.Index)
    (spec : ∀ C ∈ l, Names (f C) (g C)) :
    Copies ((l : Multiset (Piece n)).map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons K l ih =>
    exact .add (spec K (List.mem_cons_self ..))
      (ih (fun C hC => spec C (List.mem_cons_of_mem K hC)))

variable (touch : ∀ C ∈ T.pieces, (T.available T.U C ∪ T.available T.V C).Nonempty)
  (lab : Catalog T l encode B)

include touch lab in
theorem supplement_spec (r : Line) (K : Piece n) (mask : r.1 = bits K) :
    Copies ((T.pieces.erase K).val.map T.extra) (supplement B r) := by
  let remaining := l.filter fun C => decide (C ≠ K)
  have eq : (T.pieces.erase K).val = (remaining : Multiset (Piece n)) := by
    rw [←filter_ne',filter_val,←lab.exactList]
    rfl
  have beq : (B.filter fun z => !decide (z.1 = r.1)) = remaining.map encode := by
    rw [lab.listed,List.filter_map]
    unfold remaining
    apply congrArg (List.map encode)
    apply List.filter_congr
    intro C hc
    have cm := (lab.line C ((lab.mem C).mp hc)).mask
    simp [cm,mask,bits_injective.eq_iff]
  rw [supplement,eq,beq,List.map_map]
  refine named_map _ _ _ ?_
  intro C hc
  have p := (lab.mem _).mp (List.mem_filter.mp hc).1
  have data := lab.line C p
  exact low_spec (data.first.labels.append data.second.labels) (touch C p) _

structure MatchesReceipt (r : Receipt n) (q : Sale) : Prop where
  first : q.1 = bits r.U
  second : q.2.1 = bits r.V
  principal : q.2.2.1 = bits r.C
  link : Names r.link q.2.2.2.1
  swap : Names r.swap q.2.2.2.2.1
  extras : Copies r.extras.val q.2.2.2.2.2

include touch lab in
theorem buy_spec (live : T.offers.Nonempty)
    (count : T.receipt.extras.card = (T.pieces.erase T.receipt.C).card) :
    MatchesReceipt T.receipt (buy B) := by
  have ok := lab.pick_spec live
  have best : T.best ∈ T.offers := (winning
    (fun q : Piece n × Piece n => T.score q.1 q.2) index index_injective live (T.U,∅)).1
  obtain ⟨one,two⟩ := mem_product.mp best
  have both := (mem_filter.mp two).2
  let X := T.best.1
  let Y := if X = T.U then T.V else T.U
  let K := T.best.2
  have active : (T.available X K).Nonempty ∧ (T.available Y K).Nonempty := by
    by_cases same : X = T.U
    · rw [show Y = T.V from ite_eq_left same,same]
      exact both
    have eq : X = T.V := mem_singleton.mp ((mem_insert.mp one).resolve_left same)
    rw [show Y = T.U from ite_eq_right same,eq]
    exact both.symm
  have order : Two T X Y K (pick B) := ok
  have exactList : T.receipt.extras.val = (T.pieces.erase K).val.map T.extra := by
    apply Multiset.eq_of_le_of_card_le (Multiset.dedup_le _)
    rw [Multiset.card_map]
    exact count.ge
  refine ⟨order.first.mask,order.second.mask,order.mask,
    low_spec order.second.labels active.2 _,low_spec order.first.labels active.1 _,?_⟩
  rw [exactList]
  exact supplement_spec touch lab (pick B) K order.mask

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.buy_spec
