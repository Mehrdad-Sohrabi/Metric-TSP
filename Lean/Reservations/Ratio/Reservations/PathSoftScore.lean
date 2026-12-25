import Reservations.PathSoftOffer
import Reservations.PathScore

/-! # Section 6.3 equation (path:score), using the actual surviving backup

The bonus here uses the cheapest label still admitted after the
designated exclusion. Consequently its price need not be charged a
second time if an earlier minimum is lost. Only the excluded chord
mass remains, charged once to its owner.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

open Paths.Polygon.Problem (ρ ζ μ test bonus save_basic save_bonus)
namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  {b : q.HardChoice (q.portion P.tree J) J} (r : b.Release) (F : Finset (Piece n))

def successorTag (V : Piece n) := min ρ (S.book.premium (P.labels (r.take V)))

def repairGain (V : Piece n) :=
  max 0 (1+P.successorTag r V - c (r.repair F P.labels V)/R.price)

def survivor (V : Piece n) :=
  q.prize (q.portion P.tree J) J V - ∑ X ∈ F, q.bond q.F V X

def term (V : Piece n) :=
  test (P.survivor (J:=J) F V) (P.successorTag r V) (P.repairGain r F V) -
    μ*(∑ W ∈ b.forbidden V, pairSum x V W)

theorem score_actual (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ∀ V ∈ b.selected, b.after V ∉ F) (hw : ∀ V ∈ b.selected, 0 ≤ P.survivor (J:=J) F V) :
    R.price*(∑ V ∈ b.selected, P.term r F V) ≤ P.softScore r F := by
  let tree := P.atTree (mem_filter.mp hj).1
  rw [softScore,HardChoice.Release.score,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun V hv => ?_
  have hs : 0 < R.price := d.positive _
  have hl := r.link _ hv
  have hi := b.system.interior _ hv
  have ht := P.successor_charged hj (b.ordinary _ hv) hi hl.1 hl.2
  have htag : R.price*(1+P.successorTag r V) ≤ c (P.labels (r.take V)) + P.surchargeAt (r.take V) := by
    rw [successorTag,P.surchargeAt_eq (mem_inter.mp hl.1).1 ht]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_right _ _)) hs.le) ?_
    rw [Book.premium,← add_assoc]
    exact le_of_eq (q.label_price S.chords S.tracking S.nonneg _)
  have hcost := (r.backup F tree hv (hn _ hv)).2
  have hr : c (r.repair F P.labels V) ≤ c (P.labels (r.take V)) :=
    hcost _ (mem_offers.mpr ⟨_,b.admits_next tree hv (hn _ hv),tree.label_pair hl.1 hl.2⟩)
  have hμ : c (r.repair F P.labels V) ≤ R.price*μ := by
    obtain ⟨i,hi⟩ := (b.system.interior _ hv).right.2.2
    obtain ⟨hi,hh⟩ := mem_inter.mp hi
    refine le_trans (hcost i (mem_offers.mpr ⟨_,b.admits_next tree hv (hn _ hv),hi⟩)) ?_
    have h' : c i < d.s (R.level+1) := (mem_filter.mp hh).2
    rw [d.succ] at h'
    rw [price,mul_comm]
    have heq : μ = 1.07248769684326 := by norm_num [μ,Column.mu,Column.rho]
    rw [heq]; exact h'.le
  have hup : P.survivor (J:=J) F V ≤ 1 := by
    rw [survivor,b.exactCredit _ hv,testCredit]
    have hb : 0 ≤ ∑ X ∈ F, q.bond q.F V X := sum_nonneg fun _ _ => q.bond_nn hx ..
    linarith only [hb,q.loss_nn hx (q.ordinary_final (b.ordinary _ hv)),pairSum_nonneg hx.1 V (b.before V)]
  have he : 0 ≤ ∑ W ∈ b.forbidden V, pairSum x V W :=
    sum_nonneg fun _ _ => pairSum_nonneg hx.1 _ _
  have hm : 1-q.prize (q.portion P.tree J) J V + (∑ X ∈ F, q.bond q.F V X) +
      (∑ W ∈ b.forbidden V, pairSum x V W) ≤
      1-P.survivor (J:=J) F V + (∑ W ∈ b.forbidden V, pairSum x V W) := by
    rw [survivor]
    exact le_of_eq (by ring)
  rw [term,repairGain]
  rcases le_total 0 (1+P.successorTag r V - c (r.repair F P.labels V)/R.price) with h|h
  · rw [max_eq_right h]
    refine save_bonus hup htag (hc.nonneg _) hμ ?_ he hm
    rw [sub_sub_cancel,mul_div_cancel₀ _ hs.ne']
  rw [max_eq_left h,test,bonus,mul_zero,add_zero]
  exact save_basic ⟨hw V hv,hup⟩ (P.surchargeAt_nn _) htag (hc.nonneg _) hr hμ he hm

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.score_actual
