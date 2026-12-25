import Reservations.PathTriadPair

/-!
# Remaining possibilities for three terminals and one isolate
After completing the case of two or more strings, the only candidates
left on one string have a small covering-tree completion. Two failures
require a link exceeding unit mass.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W : Piece n}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem single_fail_bound (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : q.Triad J) (hm : (q.strings J).card = 1) (A : RegionalDirections B P.tree) :
    P.failures J ≤ 2 := by
  have hb := (mem_filter.mp g.rel.1).1
  have hh := untested_count g.rel (P.order.priority hx hq J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  rw [skip_eq_cycles g.rel (B.basis _ hb),g.single_count hm,rankCost,g.three] at hh
  norm_num at hh
  exact hh

theorem single_balance (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (L : q.SingleLink (B.heavy J) (q.portion P.tree J) J U W)
    (hd : 2 ≤ P.failures J) :
    P.blockNet A G J + B.completionCap J + (1+qE)*q.hardLoss J + q.loss U + q.extra U +
      0.076 ≤ ∑ e ∈ B.heavy J \ q.trialEdges (q.portion P.tree J) J, (1-q.cap e) := by
  have g := L.triad
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis J hb
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  have he : ((B.heavy J \ q.trialEdges (q.portion P.tree J) J).card:ℝ) ≤ 2 :=
    by exact_mod_cast P.single_fail_bound hx hq g L.single A
  have h₀ : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*2 := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hf)
    refine le_trans (le_add_of_nonneg_right ?_)
      ((A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G)
    exact mul_nonneg hf (Nat.cast_nonneg _)
  have hT : 0 ≤ Paths.Global.T ∧ 1 + Paths.Global.T * ((Column.f:ℝ)*2) + 0.076 ≤ Column.R := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu,
      Column.f,Column.R,Column.B]
  have hc := P.discount_count hs hj.1 hj.2.1
  rw [g.components hh] at hc
  have ht := (A.blocks J hj.1).two_tested G hx hq L hd (hsat J hj.1)
  have ho := min_le_left (P.openCost A G J) (P.countCost A J)
  conv_rhs at ho =>
    rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,g.three,g.components hh,
      g.one,g.unmarked L.single,show (P.discounted J).card = 0 by omega]
  simp only [show (3:ℕ)-2=1 by decide,Nat.cast_one,Nat.cast_zero,mul_zero,sum_empty] at ho
  have hm := sub_le_sub ho (le_refl (A.unused G J))
  rw [RegionalDirections.unused,TestBill.net,BlockTrees.prescribedLoss] at hm
  rw [← show A.blockBill G J = (A.blocks J hj.1).bill G by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]] at ht
  unfold blockNet
  unfold RegionalDirections.unused TestBill.net BlockTrees.prescribedLoss
  linarith only [hm,ht,mul_le_mul_of_nonneg_left h₀ hT.1,hT.2,
    B.refund_nn hb,q.direct_nonneg hx hq hj.1]

def singleException (J : Finset (Piece n)) :=
  (q.strings J).card = 1 ∧ q.marked J = ∅ ∧
    ((P.failures J = 1 ∧ B.completionCap J + qE*q.hardLoss J < 0.049) ∨
     (P.failures J = 2 ∧ B.completionCap J + (1+qE)*q.hardLoss J < 0.091 ∧
      ∃ e ∈ B.heavy J \ q.trialEdges (q.portion P.tree J) J, 1 < Incidence.mass x q.U e))

theorem triad_reduction (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (g : q.Triad J) (h : ¬ P.singleException J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  by_cases hm : 2 ≤ (q.strings J).card
  · exact P.triad_paid A G hx hq hs hsat g hm
  have h₁ : (q.strings J).card = 1 := by have := g.rank; omega
  refine le_trans ?_ (q.pressureCredit_nn J)
  by_contra! hn
  have hh := P.single_net A G hx hq hs hsat g h₁
  have hc : B.completionCap J < 0.258 := lt_of_not_ge fun h' =>
    hn.not_ge (P.triad_capped A G hx hq hs hsat g h₁ h')
  have ht := P.single_fail_bound hx hq g h₁ A
  have h₀ := q.hard_nn hx J
  have he := mul_nonneg qe_nonneg h₀
  have hf := P.second_le A hx g.rel
  have hp : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  apply h
  refine ⟨h₁,g.unmarked h₁,?_⟩
  rcases (by omega : P.failures J = 0 ∨ P.failures J = 1 ∨ P.failures J = 2) with hF|hF|hF
  · rw [hF,Nat.cast_zero] at hh
    exfalso
    linarith only [hn,hh,hf,he,hp]
  · rw [hF,Nat.cast_one] at hh
    exact .inl ⟨hF,by linarith only [hh,hn,hf]⟩
  have hb := (mem_filter.mp g.rel.1).1
  obtain ⟨U,W,L⟩ := g.attach h₁ (B.basis J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  have h₂ := P.single_balance A G hx hq hs hsat L hF.ge
  rcases L.pair_faces hx hq hF.ge (B:=B) rfl (by linarith only [hc]) with h'|⟨h',e⟩
  · exfalso
    linarith only [hn,h₂,h',he,h₀]
  have hv : (Column.f:ℝ) ≤ 0.167 := by norm_num [Column.f]
  exact .inr ⟨hF,by linarith only [hn,h₂,h',hv],e⟩

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.triad_reduction
