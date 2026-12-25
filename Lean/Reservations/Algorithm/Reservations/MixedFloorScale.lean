import Reservations.FloorEvaluation
import Reservations.MixedScalar

/-! The finite witness for a floor consists of twelve naturals. The test here
is performed in the rational field. Its real interpretation follows by casting. -/
namespace Reservations.Exterior.CertKernel.Mixed.ScaleCheck
open PanelChart Reservations.Exterior.CertKernel.Floor MatrixLaw
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

def pairQ (r m a : ℚ) (n : ℕ) : ℚ :=
  let th := 3 - max 0 (min m (7/4) - a)
  let fo := 4 - max 0 (min m (13/5) - 2)
  let sp := max 0 (min m 2 - 1 - a)
  if n = 3 then 11/40/2 + (1-3*(11/40))*th/18
  else if n = 4 then 1/20 + (1-4*(1/20))*((fo-sp)^2/(16*fo))
  else if n = 2 then (1-r^2)/2 else 1/(n+3*(n%2:ℕ))

def bQ (s : Spec) : ℚ := s.bN / (s.bD:ℚ)
def rQ (s : Spec) : ℚ := s.rN / (s.rD:ℚ)
def aQ (s : Spec) : ℚ := s.capN / (s.capD:ℚ)
def pairTest (s : Spec) (low : Nat) (u : Units) (n : Nat) : Bool :=
  decide ((u.pair n : ℚ) / u.den = bQ s * pairQ (if s.ramp then 0 else rQ s) (low/100) (aQ s) n)
def lenTest (s : Spec) (u : Units) (n : Nat) : Bool :=
  decide ((u.half n : ℚ) / u.den = ((rQ s)^n / n)/2)

def scale (s : Spec) (low : Nat) (u : Units) : Bool :=
  decide (0 < u.den) && [2,3,4,5,6].all (pairTest s low u) &&
  [1,2,3,4,5].all (lenTest s u) &&
  decide ((u.tail : ℚ) / u.den = bQ s * (5/36) + (rQ s)^5/5)

theorem pairQ_cast (r m a : ℚ) (n : Nat) :
    (pairQ r m a n : ℝ) = Single.charge r (11/40) (1/20) m a n := by
  simp only [pairQ, Single.charge, Single.d3, Single.d4, Single.three,
    Single.price4, Single.four, Single.unspent, Single.pairCharge]
  split_ifs <;> push_cast <;> norm_num

structure Valid (v : Knot) (low : Nat) (u : Units) : Prop where
  pos : 0 < u.den
  cost : ∀ n : Nat, 2 ≤ n → n ≤ 6 →
    (u.pair n : ℝ) / u.den =
      v.b * Single.charge (if v.ramp then 0 else v.r) 0.275 (1/20) (low/100) v.a n
  half : ∀ n : Nat, 1 ≤ n → n ≤ 5 →
    (u.half n : ℝ) / u.den = Single.lengthCharge v.r n / 2
  tail : (u.tail : ℝ) / u.den = v.b * (5/36) + Single.lengthCharge v.r 5

theorem valid {s : Spec} {low : Nat} {u : Units} (h : scale s low u = true) :
    Valid (decodeM s) low u := by
  simp only [scale, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp,hc⟩,hl⟩,ht⟩ := h
  refine ⟨hp,?_,?_,?_⟩
  · intro n hn hn'
    specialize hc n (by interval_cases n <;> decide)
    have h := congrArg (fun q : ℚ => (q : ℝ)) (of_decide_eq_true hc)
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, pairQ_cast] at h
    unfold bQ aQ rQ at h
    rw [apply_ite (fun q : ℚ => (q : ℝ))] at h
    push_cast at h
    norm_num [decodeM] at h ⊢
    exact h
  · intro n hn hn'
    specialize hl n (by interval_cases n <;> decide)
    have h := congrArg (fun q : ℚ => (q : ℝ)) (of_decide_eq_true hl)
    unfold rQ at h
    push_cast at h
    exact h
  · have h := congrArg (fun q : ℚ => (q : ℝ)) ht
    unfold rQ bQ at h
    push_cast at h
    norm_num [decodeM,Single.lengthCharge] at h ⊢
    exact h

end Reservations.Exterior.CertKernel.Mixed.ScaleCheck
