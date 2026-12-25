import CloudAwardSingleCanon
import CloudSecondAwardGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Postponed opposite tests in a high single-pair comparison. -/

noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k : J} {b d : Bool}
    {a v : A} {m n : ℕ}


open Award

def postponed (C : Source D) (q : D.SinglePair j) : Finset A :=
  (C.δ.red q.k q.c).filter fun a => ¬ D.Below (D.ht q.i) a

theorem due_opp_bound (g : D.Regular) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i) (z : Outcome J A) :
    miss (D.mark q.k) z.x * prePass C q z * dueOpp C q z *
      (1 - ind (C.inSpan z (D.value q.i q.b))) ≤
      ∑ a ∈ postponed C q, ind (dry D q.k z ∧ opp C q.k a z) := by
  have triv : 0 ≤ ∑ a ∈ postponed C q, ind (dry D q.k z ∧ opp C q.k a z) :=
    sum_nonneg fun _ _ => ind_nonneg _
  by_cases hx : z.x (D.mark q.k) = 0
  · by_cases hD : D.hgD (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c
    · have ht := D.height_top g (C.hh.nz q.k)
      have low : D.Below (D.ht q.i) (D.mark q.k) := fun l hk => ht.1 l (by omega)
      have nm : ¬ C.inSpan z (D.mark q.k) := fun h =>
        hD.1 ((D.stableR (C.rule z) z.x z.s low (D.bound q.i).le).mp h)
      have le : dueOpp C q z ≤ ∑ a ∈ postponed C q, ind (dry D q.k z ∧ opp C q.k a z) := by
        unfold dueOpp hgC
        refine sum_le_sum fun a _ => ind_imp fun mem => ⟨hx,?_,nm⟩
        exact D.LR_mono (C.rule z) z.x z.s (D.bound q.k).le mem
      simp only [miss,ind_oneP hx,prePass,ind_oneP hD,one_mul]
      exact (mul_le_of_le_one_right (D.hgC_nonneg _ _ _ _ _ _)
        (sub_le_self _ (ind_nonneg _))).trans le
    simpa only [prePass,ind_zeroP hD,mul_zero,zero_mul] using triv
  simpa only [miss,ind_zeroP hx,zero_mul] using triv

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem due_bound (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i)) (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i) :
    μ (fun z => miss (D.mark q.k) z.x * prePass C q z * dueOpp C q z *
      (1 - ind (C.inSpan z (D.value q.i q.b)))) ≤ (postponed C q).card/32 := by
  refine (H.mono (due_opp_bound (C:=C) g q hl)).trans ?_
  rw [H.sum]
  have each (a : A) (ha : a ∈ postponed C q) :
      μ (fun z => ind (dry D q.k z ∧ opp C q.k a z)) ≤ 1/32 := by
    obtain ⟨mem,high⟩ := mem_filter.mp ha
    rw [←Award.cost_none μ]
    exact Award.opp_above H g hb q mem high hl
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.due_bound
