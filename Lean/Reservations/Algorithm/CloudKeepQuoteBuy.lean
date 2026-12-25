import CloudKeepSearchBuy
import CloudKeepQuote
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of quoted prices and actual edge choices -/
noncomputable section
namespace Reservations.Paper.Basis.ScanPrice
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
open Paths.Search Paths.Polygon.Problem Bands Region.Schedule
open SmallCut MetricTSP Flex Flex.Measure
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {e : Label q.final.card}
    {v : Item} {w : Lot} {i j : Fin q.final.card}

def LedgerFor (S : q.PriceSeed) (s : ℚ) (M : Ledger) : Prop :=
  ∀ a b : Fin n, (retained s M (a.val,b.val):ℝ) = S.tracking s(a,b)

structure QuoteFor (S : q.PriceSeed) (e : Label q.final.card) (w : Lot) : Prop
    extends LotFor q e w.1 where
  track : LedgerFor S w.1.1.2 w.2.1
  chord : w.2.2 = true ↔ e ∈ S.book.chord

theorem cap_eq : (cap:ℝ) = paperStop := by
  rw [cap,Rat.cast_add,Rat.cast_mul];rfl

theorem QuoteFor.surcharge_eq (h : QuoteFor S e w) (i j : Fin n) :
    (surcharge w (i.val,j.val):ℝ) = S.book.u s(i,j) := by
  rw [surcharge,Rat.cast_add,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_div,
    h.first_eq,h.level,h.track]
  rfl

theorem QuoteFor.total_eq (h : QuoteFor S e w) (i j : Fin n) :
    (total w (i.val,j.val):ℝ) = S.book.premium s(i,j) := by
  rw [total,Rat.cast_add,h.flat_eq S,h.surcharge_eq];rfl

theorem QuoteFor.raw_eq (h : QuoteFor S e w) (i j : Fin n) :
    (raw w (i.val,j.val):ℝ) = S.book.raw e s(i,j) := by
  rw [raw,apply_ite ((↑) : ℚ → ℝ),Book.raw,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_one,h.flat_eq S,h.surcharge_eq,h.total_eq]
  exact if_congr h.chord rfl rfl

theorem QuoteFor.capped_eq (h : QuoteFor S e w)
    {G : Labels q.final.card} (hn : e ∉ G) :
    (capped w:ℝ) = S.book.rate G paperStop e := by
  obtain ⟨i,j,eq,hit,lo⟩ := h.best (raw w) (S.book.raw e) h.raw_eq
  rw [capped,eq,Rat.cast_min,cap_eq,h.raw_eq,Book.rate,ite_eq_right hn]
  apply le_antisymm
  · exact le_min' _ _ _ (fun b hb => by
      rcases mem_insert.mp hb with rfl|hm
      · exact min_le_left _ _
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
      exact (min_le_right _ _).trans (lo a ha))
  exact le_min (min'_le _ _ (mem_insert_self _ _))
    (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hit)))

theorem QuoteFor.buy_spec (h : QuoteFor S e w) {p : Bool}
    (hp : p = true ↔ e ∈ q.prescribedPool) :
    ∃ i j : Fin n, buy w p = (i.val,j.val) ∧ s(i,j) ∈ labels q.U e ∧
      ∀ b ∈ labels q.U e, target S e s(i,j) ≤ target S e b := by
  by_cases hm : e ∈ q.prescribedPool
  · rw [buy,ite_eq_left (hp.mpr hm),target,ite_eq_left hm]
    exact h.best _ _ h.total_eq
  have nb : e ∉ q.largeBridges := fun b => hm (mem_union_right _ b)
  rw [buy,ite_eq_right (mt hp.mp hm),target,ite_eq_right hm]
  have eq : capped w < cap ↔ S.book.rate q.largeBridges paperStop e < paperStop := by
    rw [← Rat.cast_lt (K:=ℝ),h.capped_eq nb,cap_eq]
  simp only [eq]
  split
  · exact h.best _ _ h.raw_eq
  exact h.best _ _ h.first_eq

end Reservations.Paper.Basis.ScanPrice
#print axioms Reservations.Paper.Basis.ScanPrice.QuoteFor.buy_spec
