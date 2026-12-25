import Reservations.TailFlat

/-!
# The last two linear prices and the switch at 0.934
-/
noncomputable section
namespace Reservations.Exterior.Score
set_option maxHeartbeats 1300000

inductive Last : ℝ → ℝ → ℝ → ℝ → Prop where
  | mixed {b : ℝ} : Last b 0.516 0.015 (0.106-0.04*b)
  | plain {b β : ℝ} (l : 0.53 ≤ β) (h : β ≤ 0.69) : Last b β 0 (0.135-0.10*b)

theorem linear_floor {b β γ t w z v : ℝ}
    (d0 : 0 ≤ firstSlope b β γ t w)
    (hk : firstSlope b β γ t w ≤ upperSlope b β t w)
    (hv : t ≤ v) (hz : z ≤ v) :
    (1-v)*upperSlope b β t w ≤ pay b β γ t w z := by
  have m : max 0 (t-z) ≤ v-z := max_le (sub_nonneg.mpr hz) (sub_le_sub_right hv _)
  unfold pay Single.payment
  linarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr hk),
    mul_nonneg d0 (sub_nonneg.mpr hz)]

theorem last_slopes {b β γ w π : ℝ} (h : Last b β γ w)
    (bl : 0.90 ≤ b) (bh : b ≤ 1) (pi : 0.39 ≤ π) :
    0 ≤ firstSlope b β γ 0.125 w ∧ firstSlope b β γ 0.125 w ≤ upperSlope b β 0.125 w ∧
    γ*b ≤ firstSlope b β γ 0.125 w*π ∧ 0.30 ≤ psi b β ∧
    upperSlope b β 0.125 w ≤ 0.62 ∧ 0 ≤ γ*b := by
  cases h with
  | mixed =>
    have d : 0.075 ≤ firstSlope b 0.516 0.015 0.125 (0.106-0.04*b) := by
      norm_num [firstSlope,psi]
      linarith
    have dd : 0 ≤ firstSlope b 0.516 0.015 0.125 (0.106-0.04*b) := by linarith
    refine ⟨dd,?_,?_,?_,?_,?_⟩
    · norm_num [firstSlope,upperSlope,psi]; linarith
    · linarith only [mul_le_mul d pi (by norm_num) dd,bh]
    · unfold psi; linarith
    · norm_num [upperSlope,psi]; linarith
    · linarith
  | plain l h =>
    have h0 := mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ b)
    have h1 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ b)
    have d : 0 ≤ firstSlope b β 0 0.125 (0.135-0.10*b) := by
      norm_num [firstSlope,psi]
      linarith
    refine ⟨d,?_,?_,?_,?_,by simp⟩
    · norm_num [firstSlope,upperSlope,psi]; linarith
    · rw [zero_mul]; exact mul_nonneg d (by linarith)
    · unfold psi; linarith
    · norm_num [upperSlope,psi]; linarith

theorem last_chances {b lam π ζ : ℝ} (bl : 0.90 ≤ b) (bh : b ≤ 1)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (ch : Chances b lam π ζ) :
    0.39 ≤ π ∧ 0.54 ≤ lam*b ∧ lam*b ≤ 0.62 ∧ ζ ≤ 0.145*b^2 := by
  obtain ⟨u,u'⟩ := lam_times hl hl' (by norm_num) bl bh
  have u0 : 0.54 ≤ lam*b := (by norm_num : (0.54:ℝ) ≤ 0.90/1.64).trans u
  have u1 : lam*b ≤ 0.62 := by linarith only [u']
  exact ⟨by linarith only [pi_lower ch u0 (by linarith)],u0,u1,ch.high bl⟩

def lastCut (b lam : ℝ) := max (0.125+0.08*(b-0.90)) (2*(lam*b)-1)
def lastV (b lam β w : ℝ) := (1-lastCut b lam)*upperSlope b β 0.125 w
def strongV (b β w : ℝ) := (1-0.145*b^2)*upperSlope b β 0.125 w

theorem price_last {b β γ w lam ρ π ζ : ℝ} (h : Last b β γ w)
    (bl : 0.90 ≤ b) (bh : b ≤ 0.934)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (ch : Chances b lam π ζ) :
    Priced b lam ρ β γ 0.125 w π ζ (initial b lam β 0.125 w) (lastV b lam β w) 0 := by
  obtain ⟨pi,u0,u1,z⟩ := last_chances bl (by linarith) hl hl' ch
  obtain ⟨dn,hk,gp,_,_,_⟩ := last_slopes h bl (by linarith) pi
  have sn := dn.trans hk
  have t : 0.125 ≤ lam*b := by linarith only [u0]
  have v0 : 0.125+0.08*(b-0.90) ≤ lastCut b lam := le_max_left _ _
  have v1 : 2*(lam*b)-1 ≤ lastCut b lam := le_max_right _ _
  have vu : lastCut b lam ≤ lam*b := max_le
    (by linarith only [u0,bh]) (by linarith only [u1])
  have vz : ζ ≤ lastCut b lam := by
    linarith only [v0,z,mul_nonneg (sub_nonneg.mpr bl) (sub_nonneg.mpr bh),bl,bh]
  refine ⟨⟨by norm_num,by norm_num⟩,dn,hk,mul_nonneg (by linarith only [u1]) sn,⟨
    linear_floor dn hk t (by linarith only [ch.short,ch.z0]),
    pay_ceiling (by norm_num) (by norm_num) hk gp,?_,?_,?_⟩,zero_le_one,.inl le_rfl⟩
  · rw [zero_mul,sub_zero]
    exact linear_floor dn hk (by linarith only [v0,bl]) vz
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left vu _) sn
  · unfold lastV initial
    linarith only [mul_le_mul_of_nonneg_right v1 sn]


structure LastPriced (b lam ρ β γ w π ζ : ℝ) : Prop where
  first : 0 ≤ firstSlope b β γ 0.125 w
  diff : firstSlope b β γ 0.125 w ≤ upperSlope b β 0.125 w
  u0 : 0 ≤ initial b lam β 0.125 w
  v0 : 0 ≤ strongV b β w
  bar0 : 0 ≤ psi b β + γ*b
  lower : initial b lam β 0.125 w ≤ pay b β γ 0.125 w π
  upper : pay b β γ 0.125 w π ≤ psi b β
  strong : strongV b β w ≤ pay b β γ 0.125 w ζ
  allowance : 1.6*(1-b)*initial b lam β 0.125 w ≤ (1-b+ρ)*psi b β

theorem price_strong {b β γ w lam ρ π ζ : ℝ} (h : Last b β γ w)
    (bl : 0.934 ≤ b) (bh : b ≤ 1) (hr : 1/16 ≤ ρ)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (ch : Chances b lam π ζ) :
    LastPriced b lam ρ β γ w π ζ := by
  have b0 : 0.90 ≤ b := by linarith only [bl]
  obtain ⟨pi,u0,u1,z⟩ := last_chances b0 bh hl hl' ch
  obtain ⟨dn,hk,gp,p0,_,g0⟩ := last_slopes h b0 bh pi
  have sn := dn.trans hk
  have vz : 0.125 ≤ 0.145*b^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) bl 2]
  have zz : 0.145*b^2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ (by linarith only [bl] : 0 ≤ b) bh 2]
  have h1 : initial b lam β 0.125 w ≤ pay b β γ 0.125 w π :=
    linear_floor dn hk (by linarith only [u0]) (by linarith only [ch.short,ch.z0])
  have h2 := pay_ceiling (by norm_num) (by norm_num) hk gp
  refine ⟨dn,hk,mul_nonneg (by linarith only [u1]) sn,mul_nonneg (sub_nonneg.mpr zz) sn,
    (by linarith only [p0,g0]),h1,h2,linear_floor dn hk vz z,?_⟩
  exact mul_le_mul (by linarith only [bl,hr]) (h1.trans h2)
    (mul_nonneg (by linarith only [u1]) sn) (by linarith only [bh,hr])

end Reservations.Exterior.Score
