import Reservations.PathDoubleRefund
import Reservations.PathDoubleWeights

/-!
# Section 6.7, exact premium slack in the one-omission case

The omitted capped average bounds every grouped average. Its mass
plus the unused incidence at the omitted ordinary end is at least
1 − f_H. This yields the credit ρ min(H, 0.42), where H is the sum
of ordinary missing incidences in the block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global Paths.Search
open Paths.Polygon.Problem (ρ rho_nn)
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {e : Label q.final.card} {B : q.BlockTrees}

theorem average_floor {a h g u z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ ρ)
    (hu : 0 ≤ u) (hg : g ≤ h) (hz : 1-(Column.fH:ℝ) ≤ z+u) :
    ρ * min h 0.42 ≤ ρ*(h+u) + a*(z-2*Column.f-g) := by
  by_cases h₁ : 0 ≤ z-2*(Column.f:ℝ)-g
  · linarith only [mul_nonneg ha h₁,mul_nonneg rho_nn hu,
      mul_le_mul_of_nonneg_left (min_le_left h 0.42) rho_nn]
  have h₂ : 0.42 ≤ h+u+(z-2*(Column.f:ℝ)-g) := by
    linarith only [hg,hz,double_values.2.2.2.2.2.1]
  linarith only [mul_le_mul_of_nonpos_right ha' (le_of_not_ge h₁),
    mul_le_mul_of_nonneg_left ((min_le_right h _).trans h₂) rho_nn]

namespace OrientedBlock.Single
variable {b : q.OrientedBlock J H T} (s : b.Single) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n)

theorem omitted_range (hx : x ∈ subtourLP n) (hq : q.Full) :
    0 ≤ Q.average x s.p ∧ Q.average x s.p ≤ ρ ∧
      Incidence.mass x q.U s.p * Q.average x s.p ≤ Q.available x s.p := by
  have hf := (mem_inter.mp (mem_sdiff.mp s.off).1).1
  have he := (mem_filter.mp hf).1
  have hz := q.prescribed_bound hx hq s.p (mem_union_left _ hf)
  obtain ⟨h₁,h₂⟩ := Q.average_range hx he hz
  exact ⟨h₁,h₂,Q.basic_available hx he hz⟩

theorem premium_group (P : b.Payers Q) (he : e ∈ b.groupEdges) :
    Q.correction x e (l e) + b.priorGain G Q l e ≤ (1-q.cap e) * Q.average x s.p := by
  have h := (P.heavier _ he).trans_eq (congrArg (Q.average x) (s.unique (P.omitted _ he)))
  have eq : 1-q.cap e = max (1-Incidence.mass x q.U e) 0 := by
    rw [cap]
    rcases le_total 1 (Incidence.mass x q.U e) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  rw [eq,Book.correction,priorGain,b.no_group_weight G he,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h) (le_max_right _ _)

include s in
theorem premium_trial (hx : x ∈ subtourLP n) (hq : q.Full) (he : e ∈ H \ b.groupEdges) :
    Q.correction x e (l e) + b.priorGain G Q l e ≤ ρ * (1-q.cap e) := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  have h := b.link_price G Q l hx hq s.h.1.sub he
  have hg : b.dirs.peer e ∉ b.dirs.grouped b.group (b.dirs.owner e) :=
    fun hm => hn (mem_filter.mpr ⟨he,hm⟩)
  rw [effective,HeavyDirections.effective,ite_eq_right hg,ite_eq_right hn,mul_zero,add_zero] at h
  rw [cap,q.oriented_mass (b.dirs.actual _ he)]
  exact h

theorem prices (hx : x ∈ subtourLP n) (hq : q.Full) (P : b.Payers Q) :
    (∑ e ∈ H, Q.correction x e (l e)) + b.preSaving G Q l ≤
      ρ*b.trialCost + b.groupCost * Q.average x s.p := by
  rw [preSaving,← sum_add_distrib,trialCost,groupCost,mul_sum,sum_mul]
  have hs : b.groupEdges ⊆ H := filter_subset _ _
  refine le_trans ?_ (add_le_add
    (sum_le_sum fun _ he => s.premium_trial G Q l hx hq he)
    (sum_le_sum fun _ he => s.premium_group G Q l P he))
  rw [sum_sdiff_eq_sub hs,sub_add_cancel]

theorem saved (hx : x ∈ subtourLP n) (hq : q.Full) (P : b.Payers Q) :
    ρ * min (q.hardLoss J) 0.42 ≤
      ρ * ((b.bill G).net + q.blockLosses J + q.hardLoss J + q.overcharge J) +
      Q.available x s.p - ((∑ e ∈ H, Q.correction x e (l e)) + b.preSaving G Q l) := by
  obtain ⟨ha,ha',hz⟩ := s.omitted_range Q hx hq
  have ho := q.loss_nn hx (q.ordinary_final (mem_inter.mp s.ho).2)
  have h₁ := average_floor ha ha' ho (s.group_bound hx) (s.omitted_mass hx hq)
  have h₂ := mul_le_mul_of_nonneg_left (s.charged G hx hq) rho_nn
  have h₃ := mul_le_mul_of_nonneg_left s.group_price ha
  have h₄ : 0 ≤ b.groupRise := sum_nonneg fun _ _ => surcharge_nn _
  have h₅ : 0 ≤ b.unusedAt := sum_nonneg fun _ he => s.margin_nn hx hq he
  linarith only [h₁,h₂,h₃,hz,s.prices G Q l hx hq P,mul_le_mul_of_nonneg_right ha' h₄,
    mul_nonneg ha h₅,mul_nonneg rho_nn (surcharge_nn (x:=x) s.v)]

end OrientedBlock.Single

theorem RegionalDirections.single_premium (A : RegionalDirections B T) (G : Edges n)
    (Q : Book q.F q.U) (l : Label q.final.card → Label n)
    {hj : J ∈ q.cyclic} (s : (A.blocks J hj).Single) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hf : A.funded Q) :
    ρ * min (q.hardLoss J) 0.42 ≤ A.premiumGap G Q l J := by
  rw [premiumGap,blockBill,dite_eq_left hj,priorAt,dite_eq_left hj,s.omitted,sum_singleton]
  exact s.saved G Q l hx hq (Classical.choice (hf J hj))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RegionalDirections.single_premium
