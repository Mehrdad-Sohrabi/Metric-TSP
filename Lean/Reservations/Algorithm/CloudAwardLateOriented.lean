import CloudAwardLateBlock
import CloudAwardLateBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Prices for the ordinary witness pair in the high comparison.
The orientation condition is used only at the lower owner. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {j t m a : J} {e u v : Bool} {y : A} {f : Price J A}
namespace Late
open Award
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    (R : Readable C) {q : D.SinglePair j}
include H g hb R

theorem oriented (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (orientation : ∀ ω, D.Oriented q (C.δ.tests C.hh ω))
    {c : A} (hc : c ∈ C.δ.red q.k q.c)
    (first : cost μ none (unpaid C q.k c (fun z => D.designPair m a u v z.x z.s)) ≤ 3/128)
    (cond : cost μ (some (D.mark q.i))
      (unpaid C q.k c (fun z => D.designPair m a u v z.x z.s)) ≤ 1/32) :
    Priced C μ q (fun z => D.designPair m a u v z.x z.s) c (5/128) := by
  have top := D.repr_top u v am rep
  have hm : D.Below (D.ht q.i) (D.mark q.k) := fun l h => top.1 l (by omega)
  obtain ⟨t,e,ti,rfl⟩ := C.δ.slots _ _ _ hc
  by_cases small : D.Below (D.ht q.i) (D.value t e)
  · exact early H hm small (Short.value _ _ _) first cond
  have kt : D.ht q.i ≤ D.ht t := by
    by_contra! h
    exact small (fun l hl => (D.top t e).1 l (by omega))
  have mt := mk.trans_le kt
  have low : D.Below (D.ht t) (D.mark q.k) := fun l h => hm l (kt.trans h)
  by_cases ne1 : D.mark q.k + D.mark t = D.value m (!u)
  · exact block H g hb mk (am.trans mk) (D.ht_ne am) kt ti low ne1
      (by intro h; subst t; exact orientation (fun _ => 0) am rep e hc (Or.inl ne1)) v
  by_cases ne2 : D.mark q.k + D.mark t = D.value a (!v)
  · have eq : D.designPair m a u v = D.designPair a m v u := by
      funext x s
      exact propext or_comm
    rw [eq]
    exact block H g hb (am.trans mk) mk (D.ht_ne am).symm kt ti low ne2
      (by intro h; subst t; exact orientation (fun _ => 0) am rep e hc (Or.inr ne2)) u
  rw [show (5:ℝ)/128 = 2*(5/256) by norm_num]
  apply basic H
  by_cases h1 : D.Top (D.ht m) (D.mark q.k + D.mark t)
  · exact own H g hb R mt ti low h1 ne1 (fun _ h h' => Or.inl ⟨h,h'⟩) e
  by_cases h2 : D.Top (D.ht a) (D.mark q.k + D.mark t)
  · exact own H g hb R (am.trans mt) ti low h2 ne2 (fun _ h h' => Or.inr ⟨h,h'⟩) e
  exact away H g hb R ti low mt (am.trans mt) (D.ht_ne am) h1 h2 e u v

def Rate (C : Source D) (q : D.SinglePair j) (r : ℝ) :=
  r ≤ 20/256 ∨ (r ≤ 21/256 ∧ ¬D.Complementary q) ∨
    ((∀ ω, D.Oriented q (C.δ.tests C.hh ω)) ∧ D.MixedRate q r)

theorem ordinary (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (cov : covers C q (fun z => D.designPair m a u v z.x z.s))
    (first : ∀ c ∈ C.δ.red q.k q.c,
      cost μ none (unpaid C q.k c (fun z => D.designPair m a u v z.x z.s)) ≤ 3/128)
    (cond : ∀ c ∈ C.δ.red q.k q.c, cost μ (some (D.mark q.i))
      (unpaid C q.k c (fun z => D.designPair m a u v z.x z.s)) ≤ 1/32)
    {r : ℝ} (rate : Rate C q r) : target C μ q r := by
  have read : Knows C (D.ht q.i) 8 (fun z => D.designPair m a u v z.x z.s) :=
    (knowDesign C m a u v).mono le_rfl (by decide)
  have flip := safe_design q mk (am.trans mk) u v
  obtain ⟨one,two⟩ := ordinary_bound H g hb (q:=q) am mk rep
  rcases rate with small | ⟨med,nc⟩ | ⟨away,lev⟩
  · refine priced H g hb R read flip cov (r:=2*(3/128)) (by norm_num)
      (fun c hc => basic H (first c hc)) ?_
    linarith only [one,small]
  · refine priced H g hb R read flip cov (r:=2*(3/128)) (by norm_num)
      (fun c hc => basic H (first c hc)) ?_
    linarith only [two nc,med]
  refine priced H g hb R read flip cov (r:=5/128) (by norm_num)
    (fun c hc => oriented H g hb R am mk rep away hc (first c hc) (cond c hc)) ?_
  rcases lev with lo|⟨hi,nc⟩
  · linarith only [one,lo]
  linarith only [two nc,hi]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.ordinary
