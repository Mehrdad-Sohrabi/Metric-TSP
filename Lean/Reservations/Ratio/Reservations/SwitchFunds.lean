import Reservations.SwitchPrice
import Reservations.PairMass

/-! # A spoke switch pays the exact extra excess and degree charges (S3) -/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Switches
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1700000
variable {n m k : ℕ} {c x d : Vec n} {P : Plan n m} {E : Attachments P k}
variable (S : Switches E) {i : Fin k} {h u s : ℝ}

def excessRise (i : Fin k) (x : Vec n) :=
  cutSum x (E.B i) - cutSum x (S.piece i)

structure Scheduled (i : Fin k) (x d : Vec n) (u h s : ℝ) : Prop where
  test : E.U i = E.A i
  split : S.piece i = E.A i ∪ E.B i
  separate : Disjoint (E.A i) (E.B i)
  allowed : E.S i = betweenEdges (E.A i) (E.B i)
  bad : E.forbidden x i ≤ 0.790
  excess : cutSum x (E.A i) ≤ 2.283
  width : h ≤ 0.07204
  lower : 0 ≤ s
  upper : s ≤ h
  price : 0 < u
  low : u ≤ d (E.edge i)
  repair : d (E.edge i) ≤ u*(1+h)
  old_price : u ≤ d (S.old i)
  near_price : d (S.near i) ≤ u*(1+s)
  far_price : d (S.far i) ≤ u*(1+s)

theorem rise (g : S.Scheduled i x d u h s) :
    S.excessRise i x = cutSum x (E.A i) - 2*E.forbidden x i := by
  have sub : betweenEdges (E.A i) (E.B i) ⊆ cutEdges (E.A i) := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp g.separate.symm hb⟩)
  rw [excessRise,g.split,forbidden,g.test,g.allowed,sum_sdiff_eq_sub sub,
    sum_betweenEdges x g.separate]
  have eq := cutSum_add_cutSum_of_disjoint x g.separate
  unfold cutSum at eq ⊢
  linarith only [eq]

theorem reward (hx : x ∈ subtourLP n) (g : S.Scheduled i x d u h s) :
    u*(h/2*S.excessRise i x + (2-0.734)*(h-s)/0.734) ≤ S.change d x i := by
  have hu := g.price
  have b : 0 ≤ E.forbidden x i := sum_nonneg fun e _ => hx.1 _
  have hr := mul_le_mul_of_nonneg_right g.repair b
  have cap : S.ceiling d i ≤ u*(1+s) := max_le g.near_price g.far_price
  have budget : h/2*S.excessRise i x + (2-0.734)*(h-s)/0.734 ≤
      1 - (1+h)*E.forbidden x i - s := by
    rw [S.rise g]
    have h0 := g.lower.trans g.upper
    have he := mul_le_mul_of_nonneg_left g.excess h0
    have eq : 1 - (1+h)*E.forbidden x i - s -
        (h/2*(cutSum x (E.A i)-2*E.forbidden x i)+(2-0.734)*(h-s)/0.734) =
        1-E.forbidden x i - (h*cutSum x (E.A i))/2 - (633/367)*h + (266/367)*s := by ring
    apply sub_nonneg.mp
    rw [eq]
    linarith only [g.bad,g.width,g.lower,he]
  unfold change benefit
  linarith only [mul_le_mul_of_nonneg_left budget hu.le,hr,g.low,g.old_price,cap]

theorem scheduled_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (u h s : Fin k → ℝ) (g : ∀ i, S.Scheduled i x d (u i) (h i) (s i)) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, u i*(h i/2*S.excessRise i x + (2-0.734)*(h i-s i)/0.734)) := by
  obtain ⟨v,w,hw,ht⟩ := S.price hn hc hx d hd
  exact ⟨v,w,hw,ht.trans (sub_le_sub_left (sum_le_sum fun i _ => S.reward hx (g i)) _)⟩

end Reservations.Incidence.Plan.Attachments.Switches
