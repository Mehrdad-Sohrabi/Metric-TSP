import Reservations.PathAdvanceSides
import Reservations.PathAdvanceKeep
import Reservations.PathAdvanceLeaf

/-!
# The exact price of reserving a pendant's owner

The two parity cases replace the three incident links by two charged
links and a reservation. The unchanged heavy link is billed at exactly
its original tracked price.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {T : Labels q.final.card}
  {U W V Y X Z : Piece n} {b m : Label n}
  {B : q.BlockTrees} {S : q.PriceSeed}

theorem strand_adj (he : (q.indexed T).Adj U V) :
    q.strand U V ∈ T ∧ Sym2.map q.U (q.strand U V) = s(U,V) := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  rw [q.strand_eq]
  exact ⟨(edgeGraph_adj.mp h).1,rfl⟩

namespace PriceRun
variable (P : PriceRun S B)

theorem current_floor (hj : J ∈ q.blocks.blocks) {i} (he : i ∈ q.portion P.tree J) :
    R.price ≤ P.currentPrice i :=
  le_add_of_le_of_nonneg ((P.atTree hj).valid he) (P.surchargeAt_nn i)

theorem removed_three (hj : J ∈ q.blocks.blocks)
    (f : q.Fork (q.portion P.tree J) J U W V Y X Z) :
    P.currentPrice (q.strand U X) + P.currentPrice (q.strand U Z) +
      P.currentPrice (q.strand U W) ≤
      ∑ i ∈ q.portion P.tree J \ q.restEdges (q.portion P.tree J) U, P.currentPrice i := by
  let T := q.portion P.tree J
  have mem {D} (h : (q.indexed T).Adj U D) : q.strand U D ∈ T \ q.restEdges T U := by
    obtain ⟨hm,eq⟩ := strand_adj h
    exact mem_sdiff.mpr ⟨hm, fun hn => (q.rest_mem.mp hn).2 (by rw [eq];simp)⟩
  have neq {D F} (h : (q.indexed T).Adj U D) (k : (q.indexed T).Adj U F) (ne : D ≠ F) :
      q.strand U D ≠ q.strand U F := by
    intro eq
    have e := congrArg (Sym2.map q.U) eq
    rw [(strand_adj h).2,(strand_adj k).2] at e
    rcases Sym2.eq_iff.mp e with he|he
    · exact ne he.2
    exact k.ne he.1
  have sub : {q.strand U X,q.strand U Z,q.strand U W} ⊆ T \ q.restEdges T U :=
    insert_subset (mem f.first) (insert_subset (mem f.second) (singleton_subset_iff.mpr (mem f.tip)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => (d.positive _).le.trans (P.current_floor hj (mem_sdiff.mp hi).1)))
  have h₁ := neq f.first f.second f.apart
  have h₂ := neq f.first f.tip f.xw
  have h₃ := neq f.second f.tip f.zw
  simp [h₁,h₂,h₃,add_assoc]

variable (A : RegionalDirections B P.tree) (G : Edges n)

theorem even_payment (hx : x ∈ subtourLP n)
    (s : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (f : q.Fork (q.portion P.tree J) J U W V Y X Z) (hz : Z ∈ q.ordinary)
    (no : ¬(J ∩ A.edits G).Nonempty) (par : Even (crossings U G))
    (hb : b ∈ betweenEdges V W)
    (pay : P.replacementPrice b + R.price*P.bestOffer A G J + P.request A G J ≤
      P.currentPrice (q.strand U X) + P.surchargeAt (q.strand U W) +
      c (P.labels (q.strand U W))*q.testCredit U Z) :
    P.accepts A G J (P.request A G J) := by
  have hj := (mem_filter.mp s.g.rel.1).1
  have hu := (mem_inter.mp f.center).2
  have hm := (P.atTree hj).label_pair (strand_adj f.second).1 (strand_adj f.second).2
  have hr := (P.atTree hj).label_pair (strand_adj f.tip).1 (strand_adj f.tip).2
  have hv : Z ∈ q.neighbors U := by rw [f.neighbors];simp
  have hZ := (P.atTree hj).end_mem (strand_adj f.second).1
    (show Z ∈ Sym2.map q.U (q.strand U Z) by rw [(strand_adj f.second).2];simp)
  have h : q.strand U Z ∈ B.prescribed :=
    mem_union.mpr (.inl (B.fixed_partial hj (strand_adj
      (s.no_extra f.center hZ (fun ht => (mem_sdiff.mp (mem_filter.mp ht).1).2 hz) f.second)).1))
  have eq : P.replacementPrice (P.labels (q.strand U Z)) = P.currentPrice (q.strand U Z) := by
    rw [replacementPrice,currentPrice,surchargeAt,ite_eq_left (.inl h)]
  refine P.accepts_replacement A G hx hj no (filter_subset _ _)
    (f.even_reserve (P.atTree hj) par hb hm hr) ((le_trans ?_ (P.removed_three hj f)))
  simp only [Rule.fee,q.test_fee (q.ordinary_final hu) hv,cost,
    Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton,eq]
  unfold currentPrice at pay ⊢
  linarith only [pay]

theorem odd_payment (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (f : q.Fork (q.portion P.tree J) J U W V Y X Z)
    (no : ¬(J ∩ A.edits G).Nonempty) (par : Odd (crossings U G))
    (hb : b ∈ betweenEdges V W) (hm : m ∈ betweenEdges Y W)
    (pay : P.replacementPrice b + P.replacementPrice m + c (P.labels (q.strand U W))*q.loss U +
      R.price*P.bestOffer A G J + P.request A G J ≤
      P.currentPrice (q.strand U X) + P.currentPrice (q.strand U Z) +
      P.currentPrice (q.strand U W)) :
    P.accepts A G J (P.request A G J) := by
  have hu := (mem_inter.mp f.center).2
  have hr := (P.atTree hj).label_pair (strand_adj f.tip).1 (strand_adj f.tip).2
  refine P.accepts_replacement A G hx hj no (filter_subset _ _)
    (f.odd_reserve (P.atTree hj) par hb hm hr) ((le_trans ?_ (P.removed_three hj f)))
  simp only [Rule.fee,q.all_fee (q.ordinary_final hu),cost,
    Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton]
  exact pay

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.even_payment
#print axioms Reservations.Bands.Region.Schedule.PriceRun.odd_payment
