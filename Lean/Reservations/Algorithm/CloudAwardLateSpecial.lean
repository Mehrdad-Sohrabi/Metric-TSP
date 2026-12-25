import CloudAwardLateCover
import CloudAwardLateOriented
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! In the special single case the special test itself has zero
remaining charge. At most one further test needs payment. -/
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

theorem upper_lt (g : D.Regular) (hh : D.Distinct) (hl : D.height (D.mark q.k) < D.ht q.i)
    (am : D.ht a < D.ht m) (rep : D.mark q.k = D.value m u + D.value a v) :
    D.ht m < D.ht q.i :=
  (D.unique_top (D.repr_top u v am rep) (D.height_top g (hh.nz q.k))).trans_lt hl

include H g hb R

theorem special (p : D.SinglePair q.k) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hs : D.mark p.k + D.mark p.i ∈ C.δ.red q.k q.c)
    (price : ∀ c ∈ C.δ.red q.k q.c, c ≠ D.mark p.k + D.mark p.i →
      cost μ none (unpaid C q.k c (fun z => D.SpecW z.x z.s p.k p.i p.c p.b)) ≤ 1/64)
    {r : ℝ} (le : r ≤ 22/256) : target C μ q r := by
  let V := fun z : Outcome J A => D.SpecW z.x z.s p.k p.i p.c p.b
  have cov : covers C q V := single_cover C p _ (fun _ _ => D.specW_of)
  have mk := upper_lt (q:=q) g C.hh hl p.earlier (p.pair.trans (add_comm _ _))
  have safeV : safe q V := fun z _ =>
    (D.specW_flip (x:=z.x) (s:=z.s) (D.ht_ne mk).symm (D.ht_ne (p.earlier.trans mk)).symm).mp
  let U := (C.δ.red q.k q.c).erase (D.mark p.k + D.mark p.i)
  have small : U.card ≤ 1 := by
    dsimp only [U]
    rw [card_erase_of_mem hs]
    have := C.δ.red_two q.k q.c
    omega
  have rem : cost μ none (residual C q V) ≤ ∑ c ∈ U, cost μ none (unpaid C q.k c V) := by
    simp only [cost_none]
    rw [←H.sum U (fun c z => ind (unpaid C q.k c V z))]
    apply H.mono
    intro z
    by_cases h : residual C q V z
    · obtain ⟨c,hc,e⟩ := (cov z h.1.2).resolve_left h.2
      have ne : c ≠ D.mark p.k + D.mark p.i := by
        rintro rfl
        exact h.2 (special_zero p hs z e)
      have m : c ∈ U := mem_erase.mpr ⟨ne,hc⟩
      exact le_trans (ind_imp (fun _ => show unpaid C q.k c V z from ⟨h.1.1,e,h.2⟩))
        (single_le_sum (fun _ _ => ind_nonneg _) m)
    rw [ind_zeroP h]
    exact sum_nonneg fun _ _ => ind_nonneg _
  have bound : ∑ c ∈ U, cost μ none (unpaid C q.k c V) ≤ ∑ _ ∈ U, (1:ℝ)/64 :=
    sum_le_sum fun c hc => price c (mem_erase.mp hc).2 (mem_erase.mp hc).1
  rw [sum_const,nsmul_eq_mul] at bound
  have sz : (U.card : ℝ) ≤ 1 := by exact_mod_cast small
  have base : toll μ q V ≤ 3/8 := special_bound H g hb (q:=q) p.earlier mk p.c p.b
  refine target_of_toll H g hb R ((knowSpec C p.k p.i p.c p.b).mono le_rfl (by decide)) safeV ?_
  linarith only [le,rem,bound,sz,base]

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.special
