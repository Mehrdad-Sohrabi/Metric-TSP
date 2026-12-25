import Reservations.PathSelectedEdits

/-!
# Section 6.3, the true savings on retained and released labels

Every retained, charged label pays its own descendant price. All unspent
tracking charges remain available for the score. Stopped labels receive
no tracking charge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)

def surchargeAt (e : Label q.final.card) : ℝ :=
  if e ∈ B.prescribed ∨ S.book.rate B.prescribed paperStop e < paperStop then
    R.price * S.tracking (P.labels e) else 0

theorem surchargeAt_nn (e) : 0 ≤ P.surchargeAt e := by
  unfold surchargeAt
  split
  · exact mul_nonneg (d.positive R.level).le (S.nonneg _)
  exact le_rfl

theorem surchargeAt_eq {e} (he : e ∈ P.tree) (hn : e ∉ P.stopped) :
    P.surchargeAt e = R.price * S.tracking (P.labels e) := by
  refine if_pos ?_
  exact or_iff_not_imp_left.mpr (fun h => lt_of_not_ge
    (fun hh => hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h⟩,hh⟩)))

theorem paid_exact :
    P.paid = (∑ J ∈ q.blocks.blocks, ∑ e ∈ q.portion P.tree J, c (P.labels e)) +
      ∑ J ∈ q.blocks.blocks, ∑ e ∈ q.portion P.tree J, P.surchargeAt e := by
  rw [q.portion_sum P.search.sub,q.portion_sum P.search.sub,← sum_add_distrib]
  rfl

theorem retained {E} (hs : E ⊆ q.portion P.tree J \ P.stopped) :
    cost (fun b => R.price * S.tracking b) (copies E P.labels) ≤
      ∑ e ∈ q.portion P.tree J, P.surchargeAt e := by
  rw [cost_copies]
  have h₁ : E ⊆ q.portion P.tree J := hs.trans sdiff_subset
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₁
    (fun e _ _ => P.surchargeAt_nn e))
  exact sum_le_sum fun e he => (P.surchargeAt_eq (mem_inter.mp (h₁ he)).1
    (mem_sdiff.mp (hs he)).2).ge

theorem retained_total (E : Finset (Piece n) → Labels q.final.card)
    (hs : ∀ J ∈ q.blocks.blocks, E J ⊆ q.portion P.tree J \ P.stopped) :
    cost (fun b => R.price * S.tracking b) (∑ J ∈ q.blocks.blocks, copies (E J) P.labels) ≤
      ∑ J ∈ q.blocks.blocks, ∑ e ∈ q.portion P.tree J, P.surchargeAt e := by
  have h : ∀ D : Finset (Finset (Piece n)), D ⊆ q.blocks.blocks →
      cost (fun b => R.price * S.tracking b) (∑ J ∈ D, copies (E J) P.labels) ≤
        ∑ J ∈ D, ∑ e ∈ q.portion P.tree J, P.surchargeAt e := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp [cost]
    | @insert J D hj ih =>
      intro hd
      rw [sum_insert hj,sum_insert hj,cost_add]
      exact add_le_add (P.retained (hs J (hd (mem_insert_self _ _))))
        (ih ((subset_insert _ _).trans hd))
  exact h _ Subset.rfl

end Reservations.Bands.Region.Schedule.PriceRun
