import Reservations.MixedCoupling
import Reservations.MixedMeanCharge
import Reservations.MixedTarget

/-! Mixed price, mass and exit bounds along the coupled path. -/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mixed
open Finset PanelChart
open Mean (I LinearRate total pressure massAt hinge Bounds)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

theorem total_rates {V : ℕ} {x y u w : ℝ} (c : Coupled V u w x y) :
    LinearRate (total V x y) 1 ∧ OneCell (total V x y 0) (total V x y 1) ∧
    ∀ t ∈ I, 0 ≤ total V x y t ∧ total V x y t ≤ 140 := by
  have hc : OneCell (total V x y 0) (total V x y 1) := by
    simpa [total,affL] using c.pcell
  have hl : LinearRate (total V x y) 1 := by
    constructor
    · intro t _
      unfold total affL
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hc.order)]
      exact hc.width
  refine ⟨hl,hc,fun t ht => ?_⟩
  have h₀ : 0 ≤ total V x y 0 := by
    simp only [total,affL,sub_zero,one_mul,zero_mul,add_zero]
    exact add_nonneg (Nat.cast_nonneg _) (c.low.trans c.wcell.order)
  have h₁ : total V x y 1 ≤ 140 := by simpa [total,affL] using c.bound
  rw [hl.line t ht]
  unfold affL
  constructor <;> nlinarith [ht.1,ht.2,hc.order]

theorem moving_mass {g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (hg : LinearRate g 1) (h : ∀ t ∈ I, 0 ≤ g t ∧ g t ≤ 140) :
    Bounds (massAt d g) 2.4 0.01 0 := by
  have hlin : LinearRate (massAt d g) 0.01 := by
    have he : massAt d g = fun t => (1-d)+(1/100)*g t := by funext t;unfold massAt;ring
    rw [he]
    exact (hg.scale _ _).weaken (by norm_num)
  refine hlin.bounds ?_
  intro t ht
  unfold massAt
  constructor <;> linarith [(h t ht).1,(h t ht).2,hd.1,hd.2]

theorem moving_pressure {g : ℝ → ℝ} (hg : LinearRate g 1)
    (hc : OneCell (g 0) (g 1)) (h : ∀ t ∈ I, 0 ≤ g t ∧ g t ≤ 140) :
    Bounds (pressure g) 2.4 0.01 0 := by
  have hlin : LinearRate (pressure g) 0.01 := by
    have he : pressure g = fun t => 2+(1/100)*hinge 100 g t := by
      funext t
      unfold pressure hinge
      push_cast
      rcases le_total (g t) 100 with hi|hi
      · rw [max_eq_left (by linarith : 1+g t/100 ≤ 2),max_eq_left (by linarith : g t-100 ≤ 0)]
        ring
      · rw [max_eq_right (by linarith : 2 ≤ 1+g t/100),max_eq_right (by linarith : 0 ≤ g t-100)]
        ring
    rw [he]
    exact ((hg.hinge_rate hc 100).scale _ _).weaken (by norm_num)
  exact hlin.bounds (fun t ht => ⟨le_max_of_le_left (by norm_num),
    max_le (by norm_num) (by linarith [(h t ht).2])⟩)


theorem price_range {v : Knot} (hv : Safe v) (P : ℝ) :
    0 ≤ priceAt v P ∧ priceAt v P ≤ 2 := by
  obtain ⟨hb,hr,_,hw,hg,_⟩ := hv
  let b := 0.516-v.bonus
  have hlo : 0 ≤ b := by unfold b;linarith [hg.2]
  have hhi : b ≤ 1 := by unfold b;linarith [hg.1]
  have hx : 0 ≤ 1-b*v.b := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 hhi).trans hb.2)
  have hy : 1-b*v.b ≤ 1 := sub_le_self _ (mul_nonneg hlo hb.1)
  have hz : 0 ≤ 1-v.r := by linarith [hr.2]
  change 0 ≤ (1-v.r)*(1-b*v.b)+v.w ∧ (1-v.r)*(1-b*v.b)+v.w ≤ 2
  exact ⟨add_nonneg (mul_nonneg hz hx) hw.1,by
    linarith only [(mul_le_of_le_one_left hx (sub_le_self 1 hr.1)).trans hy,hw.2]⟩


theorem moving_price {v : Knot} (hv : Safe v) (g : ℝ → ℝ) :
    Bounds (fun t => priceAt v (pressure g t)) 2 0 0 :=
  Bounds.const (price_range hv 0)

end Reservations.Exterior.CertKernel.Mixed
