import Reservations.PathSparseOffer

/-!
# What can remain after finite optimization

Every remaining positive deficit must violate the sparse target both
in price and in geometry. In particular the induced graph on positive
eligible witnesses cannot admit two colors. In an edited block this
test is repeated for every admissible shortest bypass after trimming.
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

open Paths.Polygon.Problem (ζ)

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def exposed (J : Finset (Piece n)) (w : Piece n → ℝ) :=
  ζ*(∑ V ∈ J, w V) - P.prior A G J - Packing.best R J w

theorem regular_sparse (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) :
    P.sparseGap A G J ≤ P.exposed A G J (q.eligibleAt (q.portion P.tree J) J G) := by
  have ht := P.offer_le A G (J:=J) (.inr (.inl ⟨hj,hn,rfl⟩))
  have he : P.reduced A G J ≤ ∑ V ∈ J, q.eligibleAt (q.portion P.tree J) J G V := by
    rw [reduced,RegionalDirections.editExcess,not_nonempty_iff_eq_empty.mp hn,sum_empty,
      sub_zero,RegionalDirections.blockBill,dite_eq_left hj]
    exact (sub_le_self _ ((A.blocks J hj).bypass_nonnegative G)).trans
      ((A.blocks J hj).positive_le G hx hj)
  unfold regularOffer at ht
  rw [sparseGap,pendingGap,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,exposed]
  linarith only [ht,mul_le_mul_of_nonneg_left he zeta_nn]

theorem edited_sparse (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (hp : p ∈ (A.blocks J hj).dirs.tests U)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U) :
    P.sparseGap A G J ≤ P.exposed A G J (y.gain G p t) := by
  have ht := P.offer_le A G (J:=J) (.inr (.inr ⟨hj,U,hu,p,t,a,y,rfl⟩))
  have hb := (mem_filter.mp hj).1
  have ho := (A.edited_test G hb hu).2.1
  have hw := (A.blocks J hj).edit_loss G y hx hq hj (P.atTree hb) a ho (ha J hj) hp
  have heq : J ∩ A.edits G = {U} :=
    eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h' => card_le_one.mp (A.one_per_block G hb) _ h' _ hu⟩
  have he : (Column.B:ℝ) = Column.f*ζ := by simp [Column.B,ζ]
  have hf := bypass_floor
  rw [sparseGap,pendingGap,reduced,RegionalDirections.editExcess,heq,card_singleton,Nat.cast_one,
    sum_singleton,RegionalDirections.blockBill,dite_eq_left hj,exposed,he]
  rw [editOffer,he] at ht
  rw [he] at hf
  linarith only [mul_le_mul_of_nonneg_left hw zeta_nn,ht,hf]

def uncovered (J : Finset (Piece n)) : Prop :=
  P.outstanding A G J ∧
  ¬ Packing.twoColors R J (q.eligibleAt (q.portion P.tree J) J G) ∧
  ∃ w, (∀ V ∈ J, 0 < w V → 0 < q.eligibleAt (q.portion P.tree J) J G V) ∧
    0 < P.exposed A G J w ∧ ¬ Packing.twoColors R J w

theorem uncovered_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) (h : 0 < P.sparseGap A G J) : P.uncovered A G J := by
  have hold := P.outstanding_of_pos A G hx hq ha hj (h.trans_le (P.sparse_le A G J))
  have hc := hold.1.1
  have hp : 0 ≤ P.prior A G J := by
    rw [prior,RegionalDirections.priorAt,dite_eq_left hc]
    exact (A.blocks J hc).pre_nonnegative G S.book P.labels
  obtain ⟨w,hs,hg⟩ : ∃ w, (∀ V ∈ J, 0 < w V →
      0 < q.eligibleAt (q.portion P.tree J) J G V) ∧ 0 < P.exposed A G J w := by
    by_cases he : (J ∩ A.edits G).Nonempty
    · obtain ⟨U,hu⟩ := he
      have hh := A.edited_here G hj hu
      rw [RegionalDirections.blockedIn,dite_eq_left hc] at hh
      obtain ⟨p,hp⟩ := (mem_filter.mp hh).2.2
      obtain ⟨_,_,t,a,_⟩ := q.options_mem.mp ((A.blocks J hc).dirs.tests_sub _ hp)
      obtain ⟨y⟩ := q.min_jump hc (P.atTree hj) a
      refine ⟨y.gain G p t,?_,h.trans_le (P.edited_sparse A G hx hq ha hc hu hp a y)⟩
      intro V _ hv
      obtain ⟨_,he',hp',_⟩ := y.gain_info hx hv
      rwa [eligibleAt,ite_eq_left he']
    exact ⟨_,fun _ _ h => h,h.trans_le (P.regular_sparse A G hx hc he)⟩
  have hn : ¬ Packing.twoColors R J w := by
    intro hn
    unfold exposed at hg
    linarith only [hg,hp,Packing.half w hn]
  exact ⟨hold,fun hh => hn (hh.mono hs),w,hs,hg,hn⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.uncovered_of_pos
