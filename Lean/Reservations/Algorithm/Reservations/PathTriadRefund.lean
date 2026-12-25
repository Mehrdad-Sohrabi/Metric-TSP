import Reservations.PathTriadSwap

/-!
# Exchange and exact trial count in the three-terminal block
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T) (E : q.HeavyDirections J F T)
theorem triad_positions (g : q.Triad J) (hm : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (sw : D.Swap E) :
    (∑ U ∈ J ∩ q.ordinary, ((E.untested U).card:ℝ)) ≤ (q.cycles J:ℝ)+2 := by
  have he := D.count_assigned
  have he' := E.count_assigned
  have hc := h.1.equal_card hf (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  simp only [sw.same,← hc] at he'
  have hbound : ((H \ q.trialEdges T J).card:ℝ) ≤ (q.cycles J:ℝ)+2 :=
    by exact_mod_cast g.failed_bound hm h t keeps
  have hu := (D.missed hs).trans hbound
  linarith only [he,he',hu]

theorem triad_debit (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : q.Triad J) (hm : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (sw : D.Swap E) :
    (∑ e ∈ F, (1-q.cap e)) ≤ (∑ U ∈ J ∩ q.ordinary, D.testCharge G U) + q.blockLosses J +
      q.overcharge J - (∑ U ∈ J ∩ q.ordinary, D.bypassShare G M U) +
      (Column.f:ℝ)*((q.cycles J:ℝ)+2) := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    E.triad_one G M hx hq g hm sw hu
  simp only [oneBill,sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  have hc := mul_le_mul_of_nonneg_left (D.triad_positions E g hm h t keeps hs hf sw)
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
variable {Seed : q.PriceSeed} (P : PriceRun Seed B) (A : RegionalDirections B P.tree) (G : Edges n)
theorem triad_refund (hx : x ∈ subtourLP n) (hq : q.Full)
    (hs : A.Saturated) (g : q.Triad J)
    (hm : 2 ≤ (q.strings J).card) :
    q.hardLoss J + (A.blockBill G J).beyond + 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J ≤
      A.unused G J + B.refund J + (Column.f:ℝ)*((q.cycles J:ℝ)+2) := by
  have hj := g.rel
  let b := A.blocks J hj.1
  have hb := (mem_filter.mp hj.1).1
  have h := P.order.priority hx hq J hb
  have t := q.portion_forest A.tree hb
  have keeps := B.fixed_on A.extendsFixed hb
  obtain ⟨F,hf,hk,hg⟩ := b.dirs.triad_basis g hm h t keeps
  obtain ⟨E,sw⟩ := b.dirs.triad_swap g hm h t keeps (hs J hj.1) hf hk hg
  have locked : B.locked J ⊆ F :=
    (inter_subset_inter Subset.rfl b.dirs.safe_inside).trans hk
  have he := B.optimize.choose_spec.exchanged hb hf locked
  have hd := he.trans (b.dirs.triad_debit E G b.bypass hx hq g hm h t keeps
    (hs J hj.1) hf sw)
  have hu : 0 ≤ (b.bill G).beyond := sum_nonneg fun U _ =>
    b.dirs.beyond_nn b.group b.main U
  rw [RegionalDirections.unused,RegionalDirections.blockBill,dite_eq_left hj.1,
    BlockTrees.refund,TestBill.net]
  rw [← b.shared_total G hx hj.1] at hd
  change B.optimize.choose.prescribedLoss J ≤ (b.bill G).shared + q.blockLosses J +
    q.overcharge J - (b.bill G).dPlus + (Column.f:ℝ)*((q.cycles J:ℝ)+2) at hd
  dsimp only [b] at hd hu
  linarith only [hd,hu]

theorem triad_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (hsat : A.Saturated) (g : q.Triad J) (hm : 2 ≤ (q.strings J).card) :
    P.blockNet A G J + B.completionCap J + q.directBudget J + (1+qE)*q.hardLoss J ≤
      q.allMarks J - 0.160 + 0.209*((q.cycles J:ℝ)+2) := by
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hh := P.order.priority hx hq J hb
  have hn := g.failed_bound hm hh (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb)
  have he : (((B.heavy J \ q.trialEdges (q.portion P.tree J) J).card:ℝ)) ≤ (q.cycles J:ℝ)+2 :=
    by exact_mod_cast hn
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  have h₀ : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*((q.cycles J:ℝ)+2) := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hf)
    refine le_trans (le_add_of_nonneg_right ?_)
      ((A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G)
    exact mul_nonneg hf (Nat.cast_nonneg _)
  have hT : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  have hc := P.discount_count hs hj.1 hj.2.1
  rw [g.components hh.1] at hc
  have hprice := P.triad_refund A G hx hq hsat g hm
  have hb₀ := min_le_left (P.openCost A G J) (P.countCost A J)
  rw [blockNet]
  refine le_trans (add_le_add (add_le_add (add_le_add (sub_le_sub (sub_le_sub hb₀ le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) ?_
  rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,g.three,g.components hh.1,
    g.one,show (P.discounted J).card = 0 by omega]
  simp only [show (3:ℕ)-2=1 by decide,Nat.cast_one,Nat.cast_zero,mul_zero]
  unfold allMarks markValue
  have hz := mul_le_mul_of_nonneg_right missed_rates.1
    (show (0:ℝ) ≤ (q.cycles J:ℝ)+2 by positivity)
  unfold untestedRate at hz
  linarith only [hz,hprice,mul_le_mul_of_nonneg_left h₀ hT,missed_rates.2.1]

end PriceRun

end Reservations.Bands.Region.Schedule
