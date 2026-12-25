import CloudAwardLateCap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A postponed translate at a witness top, excluding the matching
partner. Two fresh signs and a lower nonzero span test remain. -/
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

def unpaid (C : Source D) (j : J) (c : A) (V : Award.Event J A) :=
  fun z => Award.dry D j z ∧ Award.opp C j c z ∧ ¬ V z

theorem hit (low : D.Below (D.ht t) (D.mark j)) {z : Outcome J A}
    (h : Award.opp C j (D.value t e) z) :
    z.x (D.mark t) = 0 ∧ z.s t = !e ∧ C.inSpan z (D.mark j + D.mark t) := by
  have top : D.Top (D.ht t) (D.mark j + D.value t e) := by
    rw [add_comm]
    exact D.top_add_belowP (D.top t e) low
  obtain ⟨ht,hz⟩ := (D.entryR (C.rule z) z.x z.s t top).mp h.1
  have te : z.s t = !e := by
    apply bool_neP
    intro f
    rw [f,add_assoc,double_zero,add_zero] at hz
    exact h.2 (D.LR_mono _ _ _ (D.bound t).le hz)
  rw [te,add_assoc,D.partner] at hz
  exact ⟨ht.1,te,D.LR_mono _ _ _ (D.bound t).le hz⟩

theorem knowSpan (C : Source D) {k : ℕ} (low : D.Below k y) (hy : Short D 64 y) :
    Knows C k 1 (fun z => ind (C.inSpan z y)) :=
  Knows.pin C hy (by decide) low

theorem flip_span (C : Source D) (low : D.Below (D.ht t) y) (z : Outcome J A) :
    ind (C.inSpan {z with s := Selection.flip t z.s} y) = ind (C.inSpan z y) :=
  congrArg ind (propext (D.flip_lowerR (C.rule z) z.x z.s t low))

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (R : Readable C)
include H g hb R

theorem own {V : Award.Event J A} (mt : D.ht m < D.ht t) (tj : D.ht t < D.ht j)
    (low : D.Below (D.ht t) (D.mark j)) (zt : D.Top (D.ht m) (D.mark j + D.mark t))
    (np : D.mark j + D.mark t ≠ D.value m (!u))
    (cover : ∀ z, z.x (D.mark m) = 0 → z.s m = u → V z) (e : Bool) :
    Award.cost μ none (unpaid C j (D.value t e) V) ≤ 5/256 := by
  let Y := D.mark j + D.mark t + D.value m (!u)
  have nz : Y ≠ 0 := fun z => np (add_right_cancel (z.trans (double_zero _).symm))
  have ylow : D.Below (D.ht m) Y := D.translate m zt (!u)
  have yt : D.Below (D.ht t) Y := fun l h => ylow l (mt.le.trans h)
  have sy : Short D 64 Y :=
    (((Short.mark D j).add (Short.mark D t)).add (Short.value _ _ _)).mono (by decide)
  let G : Price J A := fun z => miss (D.mark j) z.x * miss (D.mark t) z.x * miss (D.mark m) z.x
  have kg : Knows C 0 3 G := ((knowMark C j).mul (knowMark C t)).mul (knowMark C m)
  have nm : D.mark m ≠ D.mark j + D.mark t := by
    intro f
    have h := zt.2
    rw [←f,D.mark_lower m _ le_rfl] at h
    exact zero_ne_one h
  have upper : μ G ≤ 1/8 := by
    have th := Award.triple_cost H g hb (d:=none) (by simp [Award.Good])
      (D.ht_ne tj) (D.ht_ne (mt.trans tj)) (D.ht_ne mt) nm
    simp only [Award.cost_none,Award.ind_and] at th
    exact th
  let F : Price J A := fun z => G z * ind (C.inSpan z Y)
  have middle : 2 * μ F ≤ μ G :=
    cap_half H g R nz sy kg (by decide)
      (fun z => mul_nonneg (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1)
        (miss_bounds _ _).1) (fun _ _ => rfl)
  have km : Knows C (D.ht m) 4 F := (kg.mono (Nat.zero_le _) le_rfl).mul (knowSpan C ylow sy)
  have one := coin H (!u) km (by decide) (fun z => by simp only [F,G,flip_span C ylow])
  let B : Price J A := fun z => F z * ind (z.s m = !u)
  have kt : Knows C (D.ht t) 5 B :=
    (km.mono mt.le le_rfl).mul (knowSign C m (!u))
  have two := coin H (!e) kt (by decide) (fun z => by
    simp only [B,F,G,flip_span C yt,Selection.flip,(D.ht_ne mt).symm,↓reduceIte])
  change μ B = μ F / 2 at one
  rw [Award.cost_none]
  refine le_trans (b:=μ (fun z => B z * ind (z.s t = !e))) (H.mono ?_) ?_
  · intro z
    by_cases h : unpaid C j (D.value t e) V z
    · obtain ⟨ht,te,hz⟩ := hit low h.2.1
      obtain ⟨hm,hy⟩ := (D.entryR (C.rule z) z.x z.s m zt).mp hz
      have mu : z.s m = !u := bool_neP (fun f => h.2.2 (cover z hm.1 f))
      rw [mu] at hy
      have seen : C.inSpan z Y := D.LR_mono _ _ _ (D.bound m).le hy
      have hj : z.x (D.mark j) = 0 := h.1
      rw [ind_oneP h]
      simp [B,F,G,ind,miss,hj,ht,hm.1,seen,mu,te]
    rw [ind_zeroP h]
    simp only [B,F,G]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (miss_bounds _ _).1 (miss_bounds _ _).1) (miss_bounds _ _).1)
      (ind_nonneg _)) (ind_nonneg _)) (ind_nonneg _)
  linarith only [two,one,middle,upper]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.own
