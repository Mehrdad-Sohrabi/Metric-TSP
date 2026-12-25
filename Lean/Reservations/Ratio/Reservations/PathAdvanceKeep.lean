import Reservations.PathAdvanceBidPrice

/-!
# Local replacements retaining stopped links

A local change needs to pay only for added tracked labels. All stopped
links that remain in the original forest retain their untracked status,
so no descendant fee is charged a second time.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {E : Labels q.final.card}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def replacementPrice (_P : PriceRun S B) (b : Label n) :=
  c b + R.price*S.tracking b

def currentPrice (i) := c (P.labels i) + P.surchargeAt i

theorem accepts_replacement (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (no : ¬(J ∩ A.edits G).Nonempty) (he : E ⊆ q.portion P.tree J)
    {k : Edges n} {r : Rule n}
    (valid : q.BlockKit J G (copies E P.labels + k,{r}))
    (price : cost P.replacementPrice k + Rule.fee c x r +
        R.price*P.bestOffer A G J + P.request A G J ≤
      ∑ i ∈ q.portion P.tree J \ E, P.currentPrice i) :
    P.accepts A G J (P.request A G J) := by
  let D : P.Alternative A G J := {
    kit := (copies E P.labels + k,{r})
    keep := copies (E \ P.stopped) P.labels + k
    free := E ∩ P.stopped
    index := P.labels
    valid := valid
    split := by
      rw [add_right_comm,split_copies]
    sub := inter_subset_left.trans (he.trans inter_subset_right)
    forest := isAcyclic_of_subset (inter_subset_left.trans he) (P.atTree hj).forest.acyclic
    belongs := fun _ h => (P.atTree hj).label _ (he (mem_inter.mp h).1)
    active := fun h => False.elim (no h)
    change := fun ⟨_,h⟩ => False.elim ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
    single := card_le_one.mpr fun _ h => False.elim
      ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
  }
  have quiet : D.ends = 0 := by
    refine sum_eq_zero fun V hv => Nat.cast_eq_zero.mpr (Route.quiet fun i hi => ?_)
    obtain ⟨e,hm,rfl⟩ := mem_copies.mp hi
    exact P.quiet A G hv (mem_inter.mp hm).2 (D.belongs _ hm)
  have pay : cost (fun b => R.price*S.tracking b) (copies (E \ P.stopped) P.labels) ≤
      ∑ i ∈ E, P.surchargeAt i := by
    rw [cost_copies]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show E \ P.stopped ⊆ E from sdiff_subset) (fun i _ _ => P.surchargeAt_nn i))
    exact sum_le_sum fun i hi => (P.surchargeAt_eq
      (mem_inter.mp (he (mem_sdiff.mp hi).1)).1 (mem_sdiff.mp hi).2).ge
  have cost_eq (k : Edges n) : cost P.replacementPrice k = cost c k + cost (fun b => R.price*S.tracking b) k := by
    induction k using Multiset.induction_on with
    | empty => simp [cost]
    | @cons a k ih =>
      simp only [cost,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
      rw [replacementPrice,ih]
      ring
  have cover : R.price*P.bestOffer A G J + P.request A G J ≤ D.earned := by
    rw [cost_eq,sum_sdiff_eq_sub he] at price
    simp only [currentPrice,sum_add_distrib] at price
    simp only [D,Alternative.earned,credit,Route.charge_eq,cost_add,
      Multiset.map_singleton,Multiset.sum_singleton]
    rw [cost_copies]
    linarith only [price,pay]
  have better : P.improved A G J ≤ P.bestOffer A G J := by
    rw [← P.no_edit A G hx no]
    exact (P.offer_le A G (.inl rfl)).trans (P.physical_le A G (.inl rfl))
  refine ⟨D,?_,by rw [quiet,mul_zero,add_zero]; exact cover⟩
  exact ((mul_le_mul_of_nonneg_left better (show 0 ≤ R.price from (d.positive _).le)).trans
    (le_add_of_nonneg_right (P.request_nn A G J))).trans cover

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.accepts_replacement
