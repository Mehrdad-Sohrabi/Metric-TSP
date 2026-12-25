import Reservations.HitTour

/-! Four local edits and their lower bounds. The ninth-position objective
includes the two-color credit of a single crossing. Substitutions are
available only in the seven-position run. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Panel RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7600

def permitted (nine : Bool) (N k : ℕ) (swap : Bool) :=
  if nine then decide (N = 0) && !swap
  else if k = 1 then decide (N = 0) || (decide (N = 1) && !swap)
  else (decide (N = 0) && !swap) || (decide (N = 1) && swap)

def unitGain {α : Type} [LinearOrder α] [Ring α] (nine swap : Bool) (s r z p price : α) :=
  let cap := min p (s*r)
  (s+cap)*z + (if swap then s*z+cap-(price-s) else 0) + (if nine then s*z else 0)

def groupGain {α : Type} [Ring α] (swap : Bool) (s r z p price : α) (k : ℕ) :=
  if swap then s*z-4*s*r*k-(price-s) else 2*s*z-4*s*r*k+2*p

variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} (d : Lottery G W P U c x)

noncomputable def fee (nine swap : Bool) (g : Label n) :=
  if d.t.L.card = 1 then unitGain nine swap d.s d.ρ (weight x P U) d.t.premium (c g)
  else groupGain swap d.s d.ρ (weight x P U) d.t.premium (c g) d.k

def addition (swap : Bool) (g : Label n) : Edges n := if swap then {g} else 0

theorem realizable (N : ℕ) (w : Draw P U) :
    d.score N w ≤ 0 ∨ ∃ swap : Bool, ∃ g ∈ Exchange.inner P U,
      permitted false N d.t.L.card swap = true ∧ addition swap g ≤ alternate w ∧
      d.score N w ≤ fee d false swap g := by
  obtain ⟨e,he⟩ := d.t.positive
  have hr := d.t.rem e he
  by_cases h : N = 0
  · subst N
    simp only [Lottery.score,ite_true,Lottery.initial]
    by_cases unit : d.t.L.card = 1
    · rw [ite_eq_left unit]
      right
      cases w with
      | none =>
        exact ⟨false,e,hr,by simp [permitted,unit],le_rfl,by
          simp [fee,unit,unitGain,Lottery.bonus,Lottery.unitValue,cap]⟩
      | some g =>
        rw [Lottery.bonus]
        by_cases pos : d.s * weight x P U + d.t.cap - (c g.val - d.s) ≤ 0
        · exact ⟨false,e,hr,by simp [permitted,unit],by simp [addition],by
            rw [max_eq_left pos]
            simp [fee,unit,unitGain,Lottery.unitValue,cap]⟩
        exact ⟨true,g.val,g.property,by simp [permitted,unit],le_rfl,by
          rw [max_eq_right (not_le.mp pos).le]
          simp [fee,unit,unitGain,Lottery.unitValue,cap]⟩
    rw [ite_eq_right unit]
    rcases le_total (2*d.s*weight x P U - 4*d.s*d.ρ*d.k + 2*d.rounded) 0 with le|ge
    · exact .inl (max_le le_rfl le)
    exact .inr ⟨false,e,hr,by simp [permitted,unit],by simp [addition],by
      rw [max_eq_right ge,fee,ite_eq_right unit]
      simp only [groupGain,Bool.false_eq_true,ite_false]
      linarith only [d.upper]⟩
  by_cases one : N = 1
  · subst N
    simp only [Lottery.score,ite_eq_right h,ite_true,Lottery.reduced]
    by_cases unit : d.t.L.card = 1
    · rw [ite_eq_left unit]
      exact .inr ⟨false,e,hr,by simp [permitted,unit],by simp [addition],by
        simp [fee,unit,unitGain,Lottery.unitValue,cap]⟩
    rw [ite_eq_right unit]
    cases w with
    | none => exact .inl le_rfl
    | some g =>
      rw [Lottery.bonus]
      rcases le_total (d.s*weight x P U - 4*d.s*d.ρ*d.k - (c g.val-d.s)) 0 with le|ge
      · exact .inl (max_le le_rfl le)
      exact .inr ⟨true,g.val,g.property,by simp [permitted,unit],le_rfl,by
        rw [max_eq_right ge,fee,ite_eq_right unit]
        exact le_rfl⟩
  exact .inl (by simp [Lottery.score,h,one])

theorem realizable9 (pos : 0 < d.nine) :
    ∃ g ∈ Exchange.inner P U, permitted true 0 d.t.L.card false = true ∧
      d.nine ≤ fee d true false g := by
  obtain ⟨e,he⟩ := d.t.positive
  refine ⟨e,d.t.rem _ he,rfl,?_⟩
  rw [Exchange.Bid.nine] at pos ⊢
  by_cases unit : d.t.L.card = 1
  · have k : (d.k:ℝ) = 0 := by exact_mod_cast (d.t.unit unit).2
    have cap : 0 ≤ min d.t.premium (d.s*d.ρ) :=
      le_min d.t.premium_nonneg (mul_nonneg d.base d.extra)
    rw [fee,ite_eq_left unit,k,mul_zero,sub_zero,max_eq_right (mul_nonneg d.base d.valid)]
    simp only [unitGain,ite_true,Bool.false_eq_true,ite_false]
    linarith only [mul_nonneg cap d.valid]
  rw [fee,ite_eq_right unit]
  rcases le_total (d.s * (weight x P U - 2*d.ρ*d.k)) 0 with le|ge
  · rw [max_eq_left le] at pos; linarith
  rw [max_eq_right ge]
  simp only [groupGain,Bool.false_eq_true,ite_false]
  linarith only [d.t.premium_nonneg]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.realizable
#print axioms Reservations.Exterior.Code.realizable9
