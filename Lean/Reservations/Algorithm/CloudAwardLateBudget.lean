import CloudAwardLateNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact costs of the two finite witness events. The ordinary event
saves a further unit in 256 when the two XOR coincidences are absent. -/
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
theorem knowSpec (C : Source D) (m a : J) (u v : Bool) {k : ℕ} :
    Knows C k 8 (fun z => D.SpecW z.x z.s m a u v) :=
  (knows_wants C k m u).pair ((knows_wants C k a v).pair
    ((knows_dry C k m).pair ((Knows.coin C m).pair
      (knows_wants C k a (!v)) (fun b p => b = !u ∧ p)) And) Or) Or

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    {q : D.SinglePair j}
include H g hb

theorem ordinary_bound (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v) :
    toll μ q (fun z => D.designPair m a u v z.x z.s) ≤ 22/64 ∧
    (¬ D.Complementary q → toll μ q (fun z => D.designPair m a u v z.x z.s) ≤ 21/64) := by
  let f := fun x s => miss (D.mark q.k) x * ind (D.designPair m a u v x s)
  let h := fun x s => (1 - miss (D.mark q.i) x) * f x s
  have kf : Knows C 0 5 (fun z => f z.x z.s) :=
    (knowMark C q.k).mul ((knowDesign C m a u v).map ind)
  have kh : Knows C 0 6 (fun z => h z.x z.s) :=
    ((knowMark C q.i).map (fun x => 1-x)).mul kf
  have im := D.ht_ne (mk.trans q.earlier)
  have ia := D.ht_ne (am.trans (mk.trans q.earlier))
  have first := D.witness_designR C.hh g.complete u v (D.ht_ne am) im ia
  have second := D.witness_design_homR C.hh g.complete u v (D.ht_ne am) im ia (D.mark_below q.i)
  rw [toll_eq H,H.local_mean g hb (f:=f) kf (by decide),H.local_mean g hb (f:=h) kh (by decide)]
  simp only [f,h,←mul_sum,←add_div]
  unfold designPair
  constructor
  · rw [div_le_iff₀ samples_pos]
    linarith only [first,second]
  intro nc
  have improved := D.design_improved C.hh g u v (D.ht_ne am) im ia (D.ht_ne q.earlier)
    (fun e => nc ⟨m,a,u,v,am,rep,Or.inl e⟩) (fun e => nc ⟨m,a,u,v,am,rep,Or.inr e⟩)
  unfold designPair at improved
  rw [div_le_iff₀ samples_pos]
  linarith only [first,improved]

theorem special_bound (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i) (u v : Bool) :
    toll μ q (fun z => D.SpecW z.x z.s m a u v) ≤ 3/8 := by
  let f := fun x s => miss (D.mark q.k) x * ind (D.SpecW x s m a u v)
  let h := fun x s => (1 - miss (D.mark q.i) x) * f x s
  have kf : Knows C 0 9 (fun z => f z.x z.s) :=
    (knowMark C q.k).mul ((knowSpec C m a u v).map ind)
  have kh : Knows C 0 10 (fun z => h z.x z.s) :=
    ((knowMark C q.i).map (fun x => 1-x)).mul kf
  have im := D.ht_ne (mk.trans q.earlier)
  have ia := D.ht_ne (am.trans (mk.trans q.earlier))
  have first := D.specW_cost C.hh g.complete u v (D.ht_ne am) im ia
  have second := D.spec_opposite C.hh g.complete u v (D.ht_ne am) im ia q.i
  rw [toll_eq H,H.local_mean g hb (f:=f) kf (by decide),H.local_mean g hb (f:=h) kh (by decide)]
  simp only [f,h,←mul_sum,←add_div]
  rw [div_le_iff₀ samples_pos]
  linarith only [first,second]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.ordinary_bound
#print axioms Reservations.Paper.Fair.Search.Select.Late.special_bound
