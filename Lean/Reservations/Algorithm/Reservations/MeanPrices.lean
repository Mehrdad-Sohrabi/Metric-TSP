import Reservations.MeanGeometry
import Reservations.MeanCharge

/-!
# Rates of the mean, exit pressure and price

The pressure and price each have one kink. The cell lemma ensures
neither kink lies inside an interpolation segment. The two clipped
linear functions can therefore be used even on segments whose
endpoints lie on a breakpoint.
-/
noncomputable section
namespace Reservations.Exterior.CertKernel.Mean
open Set PanelChart
set_option maxHeartbeats 850000

theorem LinearRate.scale {g : ℝ → ℝ} {r : ℝ} (hg : LinearRate g r) (a b : ℝ) :
    LinearRate (fun t => a+b*g t) (|b| * r) := by
  constructor
  · intro t ht
    rw [hg.line t ht]
    unfold affL
    ring
  · rw [show a+b*g 1-(a+b*g 0) = b*(g 1-g 0) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left hg.rate (abs_nonneg _)

theorem LinearRate.weaken {g : ℝ → ℝ} {r s : ℝ} (hg : LinearRate g r)
    (h : r ≤ s) : LinearRate g s := ⟨hg.line,hg.rate.trans h⟩

def total (V : ℕ) (x y t : ℝ) := (V:ℝ) + t + affL t x y

def hinge (j : ℕ) (g : ℝ → ℝ) (t : ℝ) := max 0 (g t-j)

def pressure (g : ℝ → ℝ) (t : ℝ) := max 2 (1+g t/100)

def massAt (d : ℝ) (g : ℝ → ℝ) (t : ℝ) := 1-d+g t/100

theorem LinearRate.hinge_rate {g : ℝ → ℝ} (hg : LinearRate g 1)
    (hc : OneCell (g 0) (g 1)) (j : ℕ) :
    LinearRate (hinge j g) 1 := by
  have hr (t : ℝ) (ht : t ∈ I) : g 0 ≤ g t ∧ g t ≤ g 1 := by
    rw [hg.line t ht]
    unfold affL
    constructor <;> nlinarith [hc.order,ht.1,ht.2]
  rcases hc.cut j with h|h
  · have hz (t : ℝ) (ht : t ∈ I) : hinge j g t = 0 :=
      max_eq_left (sub_nonpos.mpr ((hr t ht).2.trans h))
    constructor
    · intro t ht
      rw [hz t ht,hz 0 (by simp [I]),hz 1 (by simp [I])]
      simp [affL]
    · rw [hz 0 (by simp [I]),hz 1 (by simp [I])]
      norm_num
  · have hz (t : ℝ) (ht : t ∈ I) : hinge j g t = g t-j :=
      max_eq_right (sub_nonneg.mpr (h.trans (hr t ht).1))
    constructor
    · intro t ht
      rw [hz t ht,hz 0 (by simp [I]),hz 1 (by simp [I]),hg.line t ht]
      unfold affL
      ring
    · rw [hz 0 (by simp [I]),hz 1 (by simp [I]),sub_sub_sub_cancel_right]
      exact hg.rate

theorem total_rates {V : ℕ} {x y u w : ℝ} (c : Coupled V u w x y) :
    LinearRate (total V x y) 1 ∧ OneCell (total V x y 0) (total V x y 1) ∧
    ∀ t ∈ I, 0 ≤ total V x y t ∧ total V x y t ≤ 300 := by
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
  have h₁ : total V x y 1 ≤ 300 := by simpa [total,affL] using c.bound
  rw [hl.line t ht]
  unfold affL
  constructor <;> nlinarith [ht.1,ht.2,hc.order]

theorem moving_mass {g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d ∧ d ≤ 1)
    (hg : LinearRate g 1) (h : ∀ t ∈ I, 0 ≤ g t ∧ g t ≤ 300) :
    Bounds (massAt d g) 4 0.01 0 := by
  have hlin : LinearRate (massAt d g) 0.01 := by
    have he : massAt d g = fun t => (1-d)+(1/100)*g t := by funext t;unfold massAt;ring
    rw [he]
    exact (hg.scale _ _).weaken (by norm_num)
  refine hlin.bounds ?_
  intro t ht
  unfold massAt
  constructor <;> linarith [(h t ht).1,(h t ht).2,hd.1,hd.2]

theorem moving_pressure {g : ℝ → ℝ} (hg : LinearRate g 1)
    (hc : OneCell (g 0) (g 1)) (h : ∀ t ∈ I, 0 ≤ g t ∧ g t ≤ 300) :
    Bounds (pressure g) 4 0.01 0 := by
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

theorem rate_penalty (g : ℝ → ℝ) (t : ℝ) :
    max 0 (pressure g t - 3) = hinge 200 g t / 100 := by
  unfold pressure hinge
  push_cast
  rcases le_total (g t) 200 with h|h
  · have he : max 2 (1+g t/100) ≤ 3 := max_le (by norm_num) (by linarith)
    rw [max_eq_left (sub_nonpos.mpr he),max_eq_left (by linarith : g t-200 ≤ 0),zero_div]
  · rw [max_eq_right (by linarith : 2 ≤ 1+g t/100),
      max_eq_right (by linarith : 0 ≤ 1+g t/100-3),max_eq_right (by linarith : 0 ≤ g t-200)]
    ring

theorem price_range {v : Knot} (hv : Safe v) {P : ℝ} (hp : P ≤ 4) :
    0 ≤ priceAt v P ∧ priceAt v P ≤ 2 := by
  obtain ⟨hb,hr,_,hw,hg⟩ := hv
  let b := 0.53+0.16*max 0 (P-3)-v.bonus
  have hlo : 0 ≤ b := by unfold b;linarith [le_max_left (0:ℝ) (P-3),hg.2]
  have hhi : b ≤ 1 := by
    have hl : max 0 (P-3) ≤ 1 := max_le zero_le_one (by linarith)
    unfold b
    linarith [hg.1]
  have hx : 0 ≤ 1-b*v.b := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1 hhi).trans hb.2)
  have hy : 1-b*v.b ≤ 1 := sub_le_self _ (mul_nonneg hlo hb.1)
  have hz : 0 ≤ 1-v.r := by linarith [hr.2]
  change 0 ≤ (1-v.r)*(1-b*v.b)+v.w ∧ (1-v.r)*(1-b*v.b)+v.w ≤ 2
  exact ⟨add_nonneg (mul_nonneg hz hx) hw.1,by
    linarith only [(mul_le_of_le_one_left hx (sub_le_self 1 hr.1)).trans hy,hw.2]⟩

theorem moving_price {v : Knot} (hv : Safe v) {g : ℝ → ℝ} (hg : LinearRate g 1)
    (hc : OneCell (g 0) (g 1)) (h : ∀ t ∈ I, 0 ≤ g t ∧ g t ≤ 300) :
    Bounds (fun t => priceAt v (pressure g t)) 2 0.0016 0 := by
  have hlin : LinearRate (fun t => priceAt v (pressure g t)) 0.0016 := by
    let b := 0.0016*((1-v.r)*v.b)
    have he : (fun t => priceAt v (pressure g t)) =
        fun t => price 0.53 v.b v.r v.w v.bonus + (-b)*hinge 200 g t := by
      funext t
      unfold priceAt price b
      rw [rate_penalty]
      ring
    rw [he]
    refine ((hg.hinge_rate hc 200).scale _ _).weaken ?_
    have hl : 0 ≤ (1-v.r)*v.b := mul_nonneg (by linarith [hv.2.1.2]) hv.1.1
    have hu := (mul_le_of_le_one_left hv.1.1 (sub_le_self 1 hv.2.1.1)).trans hv.1.2
    unfold b
    rw [abs_neg,abs_of_nonneg (by positivity),mul_one]
    linarith
  exact hlin.bounds (fun t ht => price_range hv
    (max_le (by norm_num) (by linarith [(h t ht).2])))

end Reservations.Exterior.CertKernel.Mean
