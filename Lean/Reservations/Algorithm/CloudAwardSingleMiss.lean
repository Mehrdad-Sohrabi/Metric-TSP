import CloudAwardSingleDue
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compare failure of the early requirements to a restricted list of tests. -/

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

def activeOpp (C : Source D) (q : D.SinglePair j) : Finset A :=
  (C.δ.red q.k q.c).filter fun a => D.Below (D.ht q.i) a

theorem active_bound (C : Source D) (q : D.SinglePair j) :
    (activeOpp C q).card + (postponed C q).card ≤ 2 :=
  (Finset.card_filter_add_card_filter_not (D.Below (D.ht q.i))).trans_le (C.δ.red_two _ _)

theorem missed_test (C : Source D) (q : D.SinglePair j) (hu : ¬D.Represented (D.mark q.k))
    (z : Outcome J A) (h : ¬D.hgD (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c) :
    C.inSpan z (D.mark q.k) ∨ (∃ S ∈ D.commonTests q.k, ∀ v ∈ S, C.inSpan z v) ∨
      ∃ a ∈ activeOpp C q, C.inSpan z (D.mark q.k + a) := by
  have nd : ¬D.Double q.k := fun ⟨i,k,l,b,d,e,hk,_,left,_⟩ => hu ⟨i,k,b,d,hk,left⟩
  have lift (a : A) (ha : a ∈ D.LR (C.rule z) z.x z.s (D.ht q.i)) : C.inSpan z a :=
    D.LR_mono _ _ _ (D.bound q.i).le ha
  by_contra bad
  apply h
  refine ⟨fun hx => bad (Or.inl (lift _ hx)),?_,?_,?_⟩
  · exact fun S hs sub => bad (Or.inr (Or.inl ⟨S,hs,fun v hv => lift _ (sub hv)⟩))
  · simp only [Descending.tests,dite_eq_right nd,Finset.notMem_empty,IsEmpty.forall_iff,
      implies_true]
  exact fun a ha low hx => bad (Or.inr (Or.inr ⟨a,mem_filter.mpr ⟨ha,low⟩,lift _ hx⟩))

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem active_credit (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    (q : D.SinglePair j) (hu : ¬D.Represented (D.mark q.k))
    {u : Option A} (hd : Good D u) (hv : ValidAt D q.k u)
    (bound : cost μ u (fun z => dry D q.k z ∧ (C.inSpan z (D.mark q.k) ∨
      (∃ S ∈ D.commonTests q.k, ∀ v ∈ S, C.inSpan z v) ∨
      ∃ a ∈ activeOpp C q, C.inSpan z (D.mark q.k + a))) ≤ 3/32 + (activeOpp C q).card/16) :
    9/32 + (postponed C q).card/16 ≤
      μ (fun z => wt u z.x * (miss (D.mark q.k) z.x * prePass C q z)) := by
  have cap : ((activeOpp C q).card:ℝ) + (postponed C q).card ≤ 2 := by
    exact_mod_cast active_bound C q
  have tot := Award.dry_cost H g hb hd hv
  have costMiss : cost μ u (fun z => dry D q.k z ∧
      ¬D.hgD (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c) ≤ 3/32 + (activeOpp C q).card/16 :=
    (Award.mono H u (fun z hz => ⟨hz.1,missed_test C q hu z hz.2⟩)).trans bound
  have eq (z : Outcome J A) :
      wt u z.x * ind (dry D q.k z ∧ ¬D.hgD (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c) =
      wt u z.x * ind (dry D q.k z) - wt u z.x * (miss (D.mark q.k) z.x * prePass C q z) := by
    by_cases h : D.hgD (C.δ.tests C.hh z.ω) z.x z.s q.k q.i q.c <;>
      by_cases hx : z.x (D.mark q.k) = 0 <;> simp [dry,miss,prePass,h,hx,ind]
  unfold cost at costMiss tot
  simp only [eq,H.sub] at costMiss
  linarith only [costMiss,tot,cap]

end FairLaw
end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.active_credit
