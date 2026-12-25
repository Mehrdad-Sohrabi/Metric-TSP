import Reservations.SiteTodayNetwork
import Reservations.SiteTodayCredit
/-!
# The reached-piece deficit is covered by the low-prefix margin (§11)

The prefix is allowed to pay for all contacted components at the
cutoff. Labels internal to a single child and above threshold can
only increase the available credit. Equal-cost ties are counted high.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes.PieceBudget
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {K U V : Piece n} {t : ℝ} {T : Labels n}

namespace Board
variable (A : Board L j) (w : Band d j t) (hT : Bands.Greedy L.priorityKey T)

theorem all_pieces (w : Band d j t) (hT : Bands.Greedy L.priorityKey T) :
    L.reached T t ((A.pieces t).biUnion id) = A.pieces t := by
  ext K
  constructor
  · intro hK
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hK
    obtain ⟨J,hj,hv⟩ := mem_biUnion.mp ha
    rw [(A.locate hj).span hT w hv]; exact hj
  intro hK
  obtain ⟨a,ha⟩ := (A.locate hK).nonempty
  exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨K,hK,ha⟩,(A.locate hK).span hT w ha⟩

theorem prefix_data (w : Band d j t) (hT : Bands.Greedy L.priorityKey T) :
    L.PrefixPieces T t (A.pieces t) (L.reachedTree T t) := by
  have free : ∀ i ∈ L.active t, Disjoint (L.U i ∪ L.V i) ((A.pieces t).biUnion id) := by
    intro i hi
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨K,hK,hv⟩ := mem_biUnion.mp hb
    exact disjoint_left.mp ((A.locate hK).free w hi) ha hv
  have H := reached_prefix hT w.pos _ free
  rwa [A.all_pieces w hT] at H

theorem rent (w : Band d j t) (hT : Bands.Greedy L.priorityKey T) :
    A.burden w / 2 ≤ prefixRent c x t (A.pieces t) (L.reachedTree T t) := by
  rw [burden,sum_div]
  refine sum_le_sum fun K hK => ?_
  have z := A.locate hK
  have reached : K ∈ L.reached T t ((A.pieces t).biUnion id) := by
    rwa [A.all_pieces w hT]
  have cnt := reached_card hT reached
  have eq : (L.reachedTree T t K).filter (fun e => c e < t) = L.reachedTree T t K :=
    filter_true_of_mem fun _ he => (mem_filter.mp (mem_filter.mp
      (mem_inter.mp (mem_inter.mp he).1).2).1).2
  have cnt' : ((L.reachedTree T t K).card : ℝ) + 1 = K.card := by exact_mod_cast cnt
  rw [deficit,dite_eq_left z,eq]
  have use := setting_discount hx d j t K (z.below w) (z.proper w)
  rw [←cnt',add_sub_cancel_right] at use
  exact use

theorem margin (W : Realized L T) (w : Band d j t) (hT : Bands.Greedy L.priorityKey T) :
    ((T.filter fun e => t ≤ c e).card : ℝ) + A.burden w / 2 +
      (∑ i ∈ L.active t, W.ψ t i) ≤
      (∑ e ∈ levelSet c t, x e) + ∑ i ∈ L.active t, W.charge t i :=
  (add_le_add (add_le_add le_rfl (A.rent w hT)) le_rfl).trans
    (W.margin_pieces hT w.pos (A.prefix_data w hT))

end Board
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Board.margin
