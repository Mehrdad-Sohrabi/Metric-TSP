import Reservations.PathAdvanceEndBounds

/-!
# Integer consequences of the end estimates

Here u counts only unmarked isolates, so the small-u conclusions
apply even if many other terminals are unmarked.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def endCases (t p k m u z d : ℕ) (a : ℤ) : Prop :=
  (z = 0 → u ≤ 1 → a = 0 ∧ k ≤ 5 ∧ p ≤ 15 ∧
    (d = 0 → k = 2) ∧ (u = 0 → m = t ∧ k = 2 ∧ p = 6 ∧ d = 1)) ∧
  (0 < z → 495*a + 241*(k:ℤ) <
    488 + 268*(u:ℤ) + 549*z + 154*d + specialFee t m p) ∧
  (z = 1 → u ≤ 1 → k ≤ 12 ∧ p ≤ 35 ∧ (u = 0 → k ≤ 9 ∧ p ≤ 26) ∧
    (2 ≤ a → a = 2 ∧ k = 1 ∧ ((u = 0 ∧ p = 2) ∨ (u = 1 ∧ p = 3))))

theorem end_cases_arith {t p k m h i u z d : ℕ} {a : ℤ}
    (hk : 1 ≤ k) (hp : 2 ≤ p) (ha : 0 ≤ a)
    (size : a = (t:ℤ)-p-2*k) (marks : m ≤ t) (count : h+i = m)
    (other : u+i = p) (sub : h+p ≤ t)
    (discount : d+1 ≤ k) (parity : t % 2 = 1 → m < t)
    (two : z = 0 → 2 ≤ k)
    (bounds : endBounds t p k m h i u z d a) :
    endCases t p k m u z d a := by
  obtain ⟨first,second⟩ := bounds
  have heavy : (h:ℤ) ≤ a + 2*k := by omega
  have missing : 0 ≤ (absentClaim t m p k:ℤ) := by positivity
  refine ⟨?_,?_,?_⟩
  · intro zero few
    have classes := two zero
    rw [endExcess,ite_eq_left zero] at first second
    by_cases full : m = t
    · have even : t%2 = 0 := by omega
      rw [specialFee,ite_eq_left full] at second
      by_cases small : p = 2
      · have shape : k = 2 ∧ t = 6 := by omega
        have absent : absentClaim t m p k = 1 :=
          ite_eq_left ⟨small,shape.1,shape.2,full⟩
        omega
      omega
    rw [specialFee,ite_eq_right full] at second
    have one : u = 1 := by omega
    omega
  · intro positive
    rw [endExcess,ite_eq_right positive.ne'] at first second
    omega
  intro one few
  have positive : z ≠ 0 := by omega
  rw [endExcess,ite_eq_right positive] at first second
  have left : 378*a + 151*p < 361*(k:ℤ) + 785 + 200*u := by omega
  have right : 378*a + 200*k < 47*(p:ℤ) + 638 + specialFee t m p + 205*u := by omega
  by_cases full : m = t
  · rw [specialFee,ite_eq_left full] at second right
    have even : t%2 = 0 := by omega
    have none : u = 0 := by omega
    by_cases small : p ≤ 3
    · omega
    have near : k ≤ 10 := by omega
    by_cases ten : k = 10
    · have fixed : a = 0 ∧ p = 29 := by omega
      omega
    omega
  rw [specialFee,ite_eq_right full] at second right
  by_cases none : u = 0
  · have less : (h:ℤ) < a + 2*k := by omega
    omega
  have near : k ≤ 13 := by omega
  by_cases last : k = 13
  · omega
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.end_cases_arith
