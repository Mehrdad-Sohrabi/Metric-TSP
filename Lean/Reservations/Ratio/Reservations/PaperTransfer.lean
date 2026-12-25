import Reservations.PaperSelective

/-!
# Transfers in §13 with the manuscript's selective deletion

Both transfers are applied in a single increase on the negative C slot.
The second comparison uses the measured mean collapse of the mask
family. Each slot retains its own gain even when the two designations
have different rejection tests.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1450000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def level (j : J) (a : Rates) (e m r t : ℝ) :=
  20*T*((a.c:ℝ)-M.loss j)/3 - 2*e + 20*V*D.offset j m r t/12

theorem level_bounds {j : J} {a : Rates} {e k : ℝ}
    (hc : D.Calibrated j a) (h : M.Allow j a e k) (m r t : ℝ) :
    0 ≤ M.level j a e m r t ∧ M.level j a e m r t ≤ (a.transfer:ℝ) := by
  have hn := M.loss_nonneg j
  have hp := h.collapse
  have hu := D.offset_cap j m r t
  have hm := (D.offset_bounds j m r t).1
  unfold level
  simp only [Rates.transfer,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
    Rates.real_T,Rates.real_V,hc.cap,hc.lower]
  unfold T V at *
  constructor <;> linarith only [hn,hp,hm,hu,h.nonnegative]

def slot (j : J) (b : Bool) := 1/2+(2*M.loss j + M.gain j b)/12

def second (j : J) (m r t : ℝ) :=
  m*(7/12-M.loss j/3) + r*M.slot j true + t*M.slot j false

theorem paid_slot {j : J} {a : Rates} (b : Bool)
    (hc : D.Calibrated j a) (hz : a.Bounds) {e k : ℝ} (h : M.Allow j a e k)
    {m r t v p : ℝ} (paid : ∃ i, a.slotPaid k (M.level j a e m r t) i v p) :
    weightFactor*v + V*(max v 0)*D.offset j m r t/24 ≤
      v*p + T*v*M.slot j b +
      V*(max v 0*(1/2+(D.bias j+D.markCap j-D.jointCap j)/24)+min v 0*(7/12)) := by
  obtain ⟨i,hi⟩ := paid
  by_cases hn : 0 ≤ v
  · rw [max_eq_left hn,min_eq_right hn]
    rw [Rates.slotPaid,ite_eq_left hn] at hi
    have hb := hz.high i
    rw [hc.bias,hc.cap,hc.joint] at hb
    unfold level at hi
    have ht : weightFactor + V*D.offset j m r t/24 ≤ p + T*M.slot j b +
        V*(1/2+(D.bias j+D.markCap j-D.jointCap j)/24) := by
      unfold slot
      linarith only [hi,hb,h.gain b]
    linarith only [mul_le_mul_of_nonneg_left ht hn]
  · have hv := (lt_of_not_ge hn).le
    rw [max_eq_right hv,min_eq_left hv]
    rw [Rates.slotPaid,ite_eq_right hn] at hi
    have ht : p + T*M.slot j b + V*(7/12) ≤ weightFactor := by
      unfold slot
      linarith only [hi,hz.low i,mul_le_mul_of_nonneg_left (M.upper j b)
        (show 0 ≤ T by norm_num [T])]
    linarith only [mul_le_mul_of_nonpos_left ht hv]

theorem paid_owner {j : J} {a : Rates} (hc : D.Calibrated j a) (hz : a.Bounds)
    {e k : ℝ} (h : M.Allow j a e k) {m r t : ℝ} (hm : 0 ≤ m) {P : Plan J A}
    (paid : D.Lifted P j a e k (M.level j a e m r t) r t) :
    (1+T+V)*Cover.pHat*(m+r+t) - T*M.second j m r t - V*D.thirdPrice j m r t ≤
      D.donorPrice P j m r t := by
  have hm' : weightFactor - V*D.offset j m r t/12 ≤ 11/20-D.ownMean P j/10 +
      T*(7/12-M.loss j/3) + V*(7/12-D.markCap j/12) := by
    have bound := hz.mark
    rw [hc.cap] at bound
    have price := paid.mark
    unfold level at price
    linarith only [price,bound]
  have hw := mul_le_mul_of_nonneg_left hm' hm
  have hr := M.paid_slot true hc hz h (paid.slot true)
  have ht := M.paid_slot false hc hz h (paid.slot false)
  simp only [ite_true,Bool.false_eq_true,ite_false,weightFactor,offset] at hw hr ht
  unfold second donorPrice thirdPrice
  linarith only [hw,hr,ht]

structure Seed (P : Plan J A) (j : J) (p : D.Profile j) (e k r t : ℝ) : Prop where
  allowance : M.Allow j p.rates e k
  space : ∀ b, (p.rates.room:ℝ) ≤ D.headroom P j b
  mark : (p.rates.mark:ℝ) - e/10 ≤ 11/20-D.ownMean P j/10
  slot : ∀ b, ∃ i, p.rates.preliminary k i (if b then r else t) (23/40-D.slotMean P j b/5)

variable {M} {P : Plan J A} {j : J} {p : D.Profile j} {e k r t : ℝ}

theorem Seed.adjust (h : M.Seed P j p e k r t) (m : ℝ) {target : J → ℝ}
    (val : target j = M.level j p.rates e m r t) (b : Bool) :
    (0 ≤ D.augment P target j b ∧ D.augment P target j b ≤ 1) ∧
    D.augment P target j b * D.headroom P j b = target j := by
  obtain ⟨hn,hp⟩ := M.level_bounds p.calibrated h.allowance m r t
  rw [← val] at hn hp
  have he := h.space b
  have hu : 0 < D.headroom P j b := by linarith only [he,hp,hn,p.checked.room]
  unfold augment
  refine ⟨⟨div_nonneg hn hu.le,(div_le_iff₀ hu).mpr ?_⟩,div_mul_cancel₀ _ hu.ne'⟩
  linarith only [he,hp,p.checked.room]

theorem Seed.lifted (h : M.Seed P j p e k r t) (hh : D.Distinct) (m : ℝ)
    {target : J → ℝ} (val : target j = M.level j p.rates e m r t) :
    D.Lifted (D.enhance P (D.augment P target)) j p.rates e k (target j) r t := by
  have eq (b) := (h.adjust m val b).2
  have hx := (M.level_bounds p.calibrated h.allowance m r t).2
  constructor
  · rw [D.enhanced_mark hh,eq,eq]
    linarith only [h.mark]
  · intro b
    obtain ⟨i,hi⟩ := h.slot b
    refine ⟨i,?_⟩
    rw [D.enhanced_slot hh,eq]
    unfold Rates.preliminary at hi
    unfold Rates.slotPaid
    split_ifs at hi ⊢ <;> linarith only [hi,hx,val]

end Reservations.Selection.System.SelectiveScan
