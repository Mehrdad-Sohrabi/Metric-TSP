import Reservations.PathParallelDebit

/-!
# Section 6.7, the free-incidence comparison on parallel strings

This is the exchange comparison for any block having two terminals
and at least three strings. Its covering basis can release one full
copy of the missing incidence at every ordinary interior. The tests
and original prices remain those of the path run.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T F : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T) (E : q.HeavyDirections J F T)

theorem count_assigned : (∑ U ∈ J ∩ q.ordinary, ((D.tests U).card:ℝ)) +
    (∑ U ∈ J ∩ q.ordinary, ((D.untested U).card:ℝ)) = H.card := by
  have h := D.sum_held (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [← sum_add_distrib,← h]
  exact sum_congr rfl fun U _ => by rw [tests,untested,← Nat.cast_add,card_inter_add_card_sdiff]

theorem failed_positions (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (sw : D.Swap E) :
    (∑ U ∈ J ∩ q.ordinary, ((E.untested U).card:ℝ)) ≤ 2*q.skipSlots H J := by
  have he := D.count_assigned
  have he' := E.count_assigned
  have hc := h.1.equal_card hf (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  simp only [sw.same,← hc] at he'
  have hu := (D.missed hs).trans (untested_count hj h t keeps)
  rw [BlockTrees.rankCost,ht,Nat.sub_self,Nat.cast_zero,zero_add] at hu
  linarith only [he,he',hu]

theorem swapped_debit (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : q.relevant J) (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (sw : D.Swap E) :
    (∑ e ∈ F, (1-q.cap e)) ≤ (∑ U ∈ J ∩ q.ordinary, D.testCharge G U) + q.blockLosses J +
      q.overcharge J - (∑ U ∈ J ∩ q.ordinary, D.bypassShare G M U) +
      2*(Column.f:ℝ)*q.skipSlots H J := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    E.one_debit G M hx hq hj.1 ht hm sw hu
  simp only [oneBill,sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  have hc := mul_le_mul_of_nonneg_left (D.failed_positions E hj ht h t keeps hs hf sw)
    (show 0 ≤ (Column.f:ℝ) from Incidence.paperPolicy.nonneg)
  rw [E.deficit_eq,blockLosses,overcharge]
  have he (U) : E.testCharge G U = D.testCharge G U := by
    simp only [testCharge,weight,blockedCount,testSlot,sw.same]
  have hb (U) : E.bypassShare G M U = D.bypassShare G M U := by
    simp only [bypassShare,sw.same]
  simp only [he,hb] at hh
  linarith only [hh,hc]

end HeavyDirections

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem parallel_refund (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : A.Saturated) (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) :
    q.hardLoss J ≤ A.unused G J + B.refund J := by
  let b := A.blocks J hj.1
  have hb := (mem_filter.mp hj.1).1
  have h := P.order.priority hx hq J hb
  have t := q.portion_forest A.tree hb
  have keeps := B.fixed_on A.extendsFixed hb
  obtain ⟨F,hf,hk,hg⟩ := b.dirs.safe_basis hj ht hm h t keeps
  obtain ⟨E,sw⟩ := b.dirs.swap_exists hj ht h t keeps (hs J hj.1) hf hk hg
  have locked : B.locked J ⊆ F :=
    (inter_subset_inter Subset.rfl b.dirs.safe_inside).trans hk
  have he := B.optimize.choose_spec.exchanged hb hf locked
  have hd := he.trans (b.dirs.swapped_debit E G b.bypass hx hq hj ht hm h t keeps
    (hs J hj.1) hf sw)
  have hu : 0 ≤ (b.bill G).beyond := sum_nonneg fun U _ =>
    b.dirs.beyond_nn b.group b.main U
  rw [RegionalDirections.unused,RegionalDirections.blockBill,dite_eq_left hj.1,
    BlockTrees.refund,TestBill.net]
  rw [← b.shared_total G hx hj.1] at hd
  change B.optimize.choose.prescribedLoss J ≤ (b.bill G).shared + q.blockLosses J +
    q.overcharge J - (b.bill G).dPlus + 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J at hd
  dsimp only [b] at hd hu
  linarith only [hd,hu]

theorem parallel_price (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hs : A.Saturated) (hp : A.Parallel) (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) :
    P.blockNet A G J + (1+qE)*q.hardLoss J + q.directBudget J ≤
      2*(Column.f:ℝ)*(q.cycles J:ℝ) + q.allMarks J := by
  linarith only [P.parallel_net A G hS hp hj ht,P.parallel_refund A G hx hq hs hj ht hm]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.parallel_price
