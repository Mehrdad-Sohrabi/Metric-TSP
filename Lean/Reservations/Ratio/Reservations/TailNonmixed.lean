import Reservations.TailMiddle

/-!
# Nonmixed shares in the middle interval

The quadratic checks use a square at 0.645 and the product of distances
from the endpoints. For the cubic comparison it suffices to use c ≤ 0.30,
separating off the last interval where ψ ≤ 0.55.
-/
noncomputable section
namespace Reservations.Exterior.Score
set_option maxHeartbeats 1750000

def nonRate (b : ℝ) := 0.24+0.30*min (b-0.60) 0.20-3.75*surplus86 b
def nonW (b : ℝ) := 0.0795-0.04*(b-0.60)/0.30
def nonG (b : ℝ) := nonW b/(1-0.20)
def nonDeficit (b β : ℝ) := (1-nonRate b)*psi b β-(4+nonRate b)*nonG b
def nonV (b β : ℝ) := psi b β-0.155*b^2*nonDeficit b β

theorem rate_bounds {b : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90) :
    0 ≤ nonRate b ∧ nonRate b ≤ 0.30 ∧ nonRate b ≤ cLower b ∧
    0.021 ≤ nonDeficit b 0.69 := by
  suffices h : 0 ≤ nonRate b ∧ nonRate b ≤ 0.30 ∧
      1.64*nonRate b*(1-b) ≤ (2-b)*(1-b-0.073) ∧ 0.021 ≤ nonDeficit b 0.69 from
    ⟨h.1,h.2.1,c_middle bl bh h.2.2.1,h.2.2.2⟩
  have g : nonG b = 0.0795/(4/5)-(b-0.60)/6 := by unfold nonG nonW; ring
  unfold nonDeficit psi nonRate surplus86
  rw [g]
  by_cases h : b ≤ 0.80
  · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
    exact ⟨by linarith,by linarith,by linarith only [sq_nonneg (b-0.80),h],
      by linarith only [sq_nonneg (b-0.645),bl,h]⟩
  rw [min_eq_right (by linarith)]
  by_cases h' : b ≤ 0.86
  · rw [max_eq_left (by linarith)]
    exact ⟨by norm_num,by norm_num,by linarith only [sq_nonneg (b-0.86),h'],by linarith⟩
  rw [max_eq_right (by linarith)]
  have prod := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h')) (sub_nonneg.mpr bh)
  exact ⟨by linarith,by linarith,by linarith only [prod,h',bh],by linarith only [prod,h',bh]⟩

theorem non_bounds {b β : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (be : 0.53 ≤ β) (be' : β ≤ 0.69) :
    0.049 ≤ nonG b ∧ nonG b ≤ 0.10 ∧ 0.35 ≤ psi b β ∧ psi b β ≤ 1 ∧
    0 ≤ nonDeficit b β ∧ nonDeficit b β ≤ psi b β ∧ 0 ≤ psi b β-4*nonG b := by
  obtain ⟨c0,c1,_,df⟩ := rate_bounds bl bh
  have g : nonG b = 0.0795/(4/5)-(b-0.60)/6 := by unfold nonG nonW; ring
  have g0 : 0.049 ≤ nonG b := by linarith only [g,bh]
  have g1 : nonG b ≤ 0.10 := by linarith only [g,bl]
  have b0 : 0 ≤ b := by linarith only [bl]
  have p0 : 0.35 ≤ psi b β := by
    unfold psi
    linarith only [mul_le_mul be' bh b0 (by norm_num)]
  have p1 : psi b β ≤ 1 := (sub_le_self (0.999999:ℝ) (mul_nonneg (by linarith only [be] : 0 ≤ β) b0)).trans
    (by norm_num)
  have dd : 0 ≤ nonDeficit b β := by
    have h : psi b 0.69 ≤ psi b β := sub_le_sub_left (mul_le_mul_of_nonneg_right be' b0) _
    unfold nonDeficit at df ⊢
    linarith only [df,mul_le_mul_of_nonneg_left h (by linarith only [c1] : 0 ≤ 1-nonRate b)]
  have ds : nonDeficit b β ≤ psi b β-4*nonG b := by
    unfold nonDeficit
    linarith only [mul_nonneg c0 (by linarith only [p0,g0] : 0 ≤ psi b β+nonG b)]
  exact ⟨g0,g1,p0,p1,dd,by linarith only [ds,g0],dd.trans ds⟩

theorem non_ratio {b β lam : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (be : 0.53 ≤ β) (be' : β ≤ 0.69) (hl' : lam ≤ 0.62) :
    nonV b β ≤ 2*initial b lam β 0.20 (nonW b) := by
  obtain ⟨g0,_,p0,_,_,_,_⟩ := non_bounds bl bh be be'
  have gn : 0 ≤ nonG b := by linarith only [g0]
  have pn : 0 ≤ psi b β := by linarith only [p0]
  have sn := add_nonneg pn gn
  have b0 : 0 ≤ b := by linarith only [bl]
  have hc := (rate_bounds bl bh).2.1
  have upper := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl' b0) sn
  have paid := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc sn) (sq_nonneg b)
  have B : 0.34 ≤ 2-1.24*b-0.155*b^2*4.30 := by
    linarith only [bh,pow_le_pow_left₀ b0 bh 2]
  have bp := mul_le_mul B g0 (by norm_num) (by linarith only [B])
  have A : -(0.016:ℝ) ≤ (1-1.24*b+0.155*b^2*0.70)*psi b β := by
    by_cases h : b ≤ 0.86
    · have h0 : 0 ≤ 1-1.24*b+0.155*b^2*0.70 := by
        linarith only [h,sq_nonneg (b-0.86)]
      linarith only [mul_nonneg h0 pn]
    have h0 : -(0.029:ℝ) ≤ 1-1.24*b+0.155*b^2*0.70 := by
      linarith only [bh,sq_nonneg (b-0.90)]
    have h1 : psi b β ≤ 0.55 := by
      unfold psi
      linarith only [mul_le_mul_of_nonneg_right be b0,h]
    linarith only [mul_le_mul_of_nonneg_right h0 pn,h1]
  change nonV b β ≤ 2*((1-lam*b)*(psi b β+nonG b))
  unfold nonV nonDeficit
  linarith only [A,bp,upper,paid]

theorem price_nonmixed {b β lam ρ π ζ : ℝ} (bl : 0.60 ≤ b) (bh : b ≤ 0.90)
    (be : 0.53 ≤ β) (be' : β ≤ 0.69)
    (hl : 1/1.64 ≤ lam) (hl' : lam ≤ 0.62) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (ch : Chances b lam π ζ) :
    Priced b lam ρ β 0 0.20 (nonW b) π ζ (initial b lam β 0.20 (nonW b)) (nonV b β)
      (nonRate b) := by
  obtain ⟨g0,g1,p0,p1,df,df',d⟩ := non_bounds bl bh be be'
  obtain ⟨c0,_,cc,_⟩ := rate_bounds bl bh
  have c1 := cc.trans (c_lower (le_refl b) (by linarith only [bh]) hl hr')
  have D : firstSlope b β 0 0.20 (nonW b) = psi b β - 4*nonG b := by
    unfold firstSlope nonG
    ring
  have S : upperSlope b β 0.20 (nonW b) = psi b β+nonG b := rfl
  have d0 := D.symm ▸ d
  apply middle_price bl bh hl hl' hr hr' ch le_rfl (by norm_num) c0 c1 d0
  · rw [D,S]
    linarith only [g0]
  · rw [zero_mul]
    exact mul_nonneg d0 ch.pi0
  · rw [D,S]
    have h := mul_le_mul_of_nonneg_left (ch.mid bl) df
    unfold nonV nonDeficit at *
    linarith only [h]
  · have u := (middle_chances bl bh hl hl' ch).2.2.2
    have b2 : 0.155*b^2 ≤ 0.126 := by
      linarith only [pow_le_pow_left₀ (by linarith only [bl] : 0 ≤ b) bh 2]
    rw [initial,S,nonV]
    linarith only [mul_le_mul b2 df' df (by norm_num),
      mul_le_mul_of_nonneg_right u (by linarith only [p0,g0] : 0 ≤ psi b β+nonG b),p0,g1]
  · exact non_ratio bl bh be be' hl'

end Reservations.Exterior.Score
