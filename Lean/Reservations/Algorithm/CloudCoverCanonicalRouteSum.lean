import CloudCoverCanonicalRoute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Aggregating coincident occurrences preserves the value of
every evaluation function, including both linear masks and the
constant-one objective. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Routing
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
    [Fintype I] [Fintype J]

variable [Fintype A] [DecidableEq A]

def payout (id : I → ℕ) (z : I ⊕ J) : Prop :=
  Sum.elim (IsFirst D id) (fun _ => True) z

def address (z : I ⊕ J) := Sum.elim D.raw D.mark z

theorem payout_value (hh : D.Distinct) (g : D.Regular)
    {id : I → ℕ} (hid : Function.Injective id)
    (W : A → ℝ) (hz : ∀ a, ¬ D.Ordinary a → (∀ j, D.mark j ≠ a) → W a = 0)
    (f : A → ℝ) :
    (∑ i, charge D id W i * f (D.raw i)) + (∑ j, W (D.mark j) * f (D.mark j)) =
      ∑ a ∈ univ.erase 0, W a * f a := by
  let source := univ.filter (payout D id)
  let target := (univ.erase (0:A)).filter fun a => D.Ordinary a ∨ ∃ j, D.mark j = a
  calc
    _ = ∑ z ∈ source, W (address D z) * f (address D z) := by
      simp only [source,sum_filter,Fintype.sum_sum_type,payout,address,Sum.elim_inl,
        Sum.elim_inr,charge,ite_mul,zero_mul]
      congr 1
      exact sum_congr rfl fun j _ => (ite_eq_left True.intro).symm
    _ = ∑ a ∈ target, W a * f a := by
      refine sum_bij (fun z _ => address D z) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro (i|j) h
        · have hi : IsFirst D id i := (mem_filter.mp h).2
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hi.1,mem_univ _⟩,.inl ⟨i,rfl⟩⟩
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hh.nz j,mem_univ _⟩,.inr ⟨j,rfl⟩⟩
      · rintro (i|j) h (k|l) ht e
        · have hi : IsFirst D id i := (mem_filter.mp h).2
          have hk : IsFirst D id k := (mem_filter.mp ht).2
          exact congrArg Sum.inl (hid (le_antisymm (hi.2 k e.symm) (hk.2 i e)))
        · exact (g.off l i e.symm).elim
        · exact (g.off j k e).elim
        exact congrArg Sum.inr (hh.inj e)
      intro a ha
      obtain ⟨h,h'⟩ := mem_filter.mp ha
      rcases h' with ⟨i,rfl⟩|⟨j,rfl⟩
      · let S := univ.filter fun k => D.raw k = D.raw i
        have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
        obtain ⟨k,hk,hmin⟩ := exists_min_image S id ne
        have eq := (mem_filter.mp hk).2
        have first : IsFirst D id k := by
          refine ⟨eq.symm ▸ (mem_erase.mp h).1,fun l he => ?_⟩
          exact hmin l (mem_filter.mpr ⟨mem_univ _,he.trans eq⟩)
        exact ⟨.inl k,mem_filter.mpr ⟨mem_univ _,first⟩,eq⟩
      exact ⟨.inr j,mem_filter.mpr ⟨mem_univ _,True.intro⟩,rfl⟩
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro x hx he
      have h : ¬(D.Ordinary x ∨ ∃ j, D.mark j = x) := fun hp => he (mem_filter.mpr ⟨hx,hp⟩)
      rw [hz _ (fun ho => h (.inl ho)) (fun j e => h (.inr ⟨j,e⟩)),zero_mul]

theorem route_value (hh : D.Distinct) (g : D.Regular)
    {id : I → ℕ} (hid : Function.Injective id)
    (W : A → ℝ) (hz : ∀ a, ¬ D.Ordinary a → (∀ j, D.mark j ≠ a) → W a = 0)
    (f : A → ℝ) :
    let v := charge D id W
    D.evaluation (isolate D v) (v ∘ D.p) (v ∘ D.v) (W ∘ D.mark) f =
      ∑ a ∈ univ.erase 0, W a * f a := by
  intro v
  rw [← payout_value D hh g hid W hz]
  simp only [evaluation,isolate,sub_mul,sum_sub_distrib,collect_sum,Function.comp_apply,
    value,slot,Bool.false_eq_true,ite_false,ite_true,sum_add_distrib]
  unfold v
  ring

end Reservations.Paper.Fair.Search.Routing
#print axioms Reservations.Paper.Fair.Search.Routing.route_value
