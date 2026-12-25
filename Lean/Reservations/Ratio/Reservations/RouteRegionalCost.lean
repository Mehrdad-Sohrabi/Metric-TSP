import Reservations.RouteSearch

/-! # Cancellation of the component count at each level -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
open Paths.Graphic
variable (R : d.Region)
  {T : Labels (L.localPlan R).final.card}

def pairProfit (R : d.Region) := ∑ s ∈ (L.localPlan R).steps, s.profit x

theorem profit_floor : 0.12755*(L.localPlan R).steps.card ≤ L.pairProfit R := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun s hs => ((L.localPlan R).selected _ hs).profitable hx

theorem step_cost (hc : IsMetric c) :
    let q := L.localPlan R
    q.reserveBill (L.pairTariff R) + R.price*L.pairProfit R + (∑ i ∈ q.F, L.creditAt R i) ≤
      R.price*q.attachmentCount + L.budget R +
        limitPrice R*(∑ s ∈ q.steps, (s.increase R:ℝ)) := by
  intro q
  have g := sum_le_sum (s := q.steps) (fun s hs => L.quote_paid hc hs)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at g
  have hh : (∑ s ∈ q.steps, ∑ i ∈ picked s, L.funds i) +
      (∑ i ∈ q.F, L.creditAt R i) ≤ L.budget R := q.pooled hc _ (fun _ h => L.funds_nn hc h)
  unfold reserveBill Region.Step.dueStep
  rw [sum_add_distrib,← mul_sum]
  unfold pairProfit attachmentCount limitPrice Region.Step.ceiling
  rw [Grid.mu_eq]
  linarith only [g,hh]

theorem at_rank (h : Forest T (L.localPlan R).F) :
    (T.card:ℝ)*R.price + R.price*(L.localPlan R).attachmentCount = rankBill R := by
  let q := L.localPlan R
  have hi := q.decompose (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hi
  have ht := h.count q.F_sub
  rw [← q.pieces_card,q.piece_count] at ht
  have hj : 1 ≤ R.children.card := le_trans (by norm_num) R.two_children
  rw [rankBill,Nat.cast_sub hj,Nat.cast_one,mul_comm R.price,← add_mul]
  congr 1
  unfold attachmentCount
  linarith only [hi,ht]

theorem final_cost (hn : 3 ≤ n) (hq : (L.localPlan R).Full)
    (ht : Forest T (L.localPlan R).F) :
    let q := L.localPlan R
    q.CanRoute (L.pathTariff R) (L.pairTariff R)
      (q.reserveBill (L.pairTariff R) +
        ((T.card:ℝ)*R.price + ∑ i ∈ T, L.addOn R i) - rate*R.price*q.target (q.portion T)) := by
  intro q
  have a : Fin n := ⟨0,by omega⟩
  have : Nonempty (Label n) := ⟨s(a,a)⟩
  have ex : ∀ i ∈ T, ∃ e ∈ labels q.U i, L.pathTariff R e = R.price + L.addOn R i := by
    intro i hi
    obtain ⟨e,he,_⟩ := q.label_upper (ht.sub hi)
    obtain ⟨b,hb,hk⟩ := (labels q.U i).exists_min_image (L.pathTariff R) ⟨e,he⟩
    exact ⟨b,hb,by rw [addOn,least_eq hb hk]; ring⟩
  choose! l hl hp using ex
  have h := q.regional_offer hx hq (T := q.portion T) (l := l)
    (fun _ hj => ⟨hj,q.portion_forest ht hj,fun i hi => hl i (mem_inter.mp hi).1⟩)
    (L.path_tag _) (L.pair_tag _)
  rw [pathBill,forestBill,q.portion_sum ht.sub,sum_congr rfl hp,sum_add_distrib,
    sum_const,nsmul_eq_mul] at h
  exact h

def netPrice (B : (L.localPlan R).BlockTrees) (T : Labels (L.localPlan R).final.card) :=
  rankBill R + L.budget R + limitPrice R*((L.localPlan R).D/2) +
    (Column.rho:ℝ)*R.price*L.specified R B - R.price*L.pairProfit R -
    rate*R.price*(L.localPlan R).target ((L.localPlan R).portion T)

theorem charged_region (hn : 3 ≤ n) (hc : IsMetric c) (hq : (L.localPlan R).Full)
    (B : (L.localPlan R).BlockTrees) :
    ∃ T, Forest T (L.localPlan R).F ∧ B.fixed ⊆ T ∧
      (L.localPlan R).CanRoute (L.pathTariff R) (L.pairTariff R) (L.netPrice R B T) := by
  obtain ⟨T,hT,hk,hc'⟩ := L.forest_price R hc hq B
  refine ⟨T,hT,hk,(L.final_cost R hn hq hT).mono ?_⟩
  unfold netPrice
  linarith only [hc',L.at_rank R hT,L.step_cost R hc]

end Schedules

end Reservations.Bands
