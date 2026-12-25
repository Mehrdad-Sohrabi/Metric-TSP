import Reservations.CloudJointBins
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Charging unassigned rows. The fee subtraction leaves the matching
on the actual site indices, so it can be used by the portfolio. -/
namespace Reservations.Manuscript.Sparse
open Classical Finset

theorem fees_paid {ι α : Type*} [DecidableEq α] [DecidableEq ι] [Nonempty α]
    {S : Finset ι} {v : ι → Finset α} {k : ℕ} {cap : ℝ}
    (pay : ι → ℝ) (nn : 0 ≤ cap) (maxpay : ∀ i ∈ S, pay i ≤ cap)
    (matching : ∃ f : S → Fin k ⊕ α, Function.Injective f ∧
      ∀ i a, f i = Sum.inr a → a ∈ v i.val) :
    ∃ A ⊆ S, ∃ e : ι → α, Set.InjOn e A ∧ (∀ i ∈ A, e i ∈ v i) ∧
      ∑ i ∈ S, pay i ≤ (∑ i ∈ A, pay i) + cap * k := by
  obtain ⟨f,inj,mem⟩ := matching
  let d : α := Classical.arbitrary α
  let e : ι → α := fun i => if h : i ∈ S then Sum.elim (fun _ => d) id (f ⟨i,h⟩) else d
  let A := S.filter fun i => ∃ h : i ∈ S, f ⟨i,h⟩ = .inr (e i)
  have sub : A ⊆ S := filter_subset _ _
  have stamped (i) (hi : i ∈ A) : f ⟨i,sub hi⟩ = .inr (e i) :=
    (mem_filter.mp hi).2.choose_spec
  refine ⟨A,sub,e,?_,fun i hi => mem _ _ (stamped i hi),?_⟩
  · intro i hi j hj eq
    exact congrArg Subtype.val (inj ((stamped i hi).trans
      ((congrArg Sum.inr eq).trans (stamped j hj).symm)))
  have n : (S \ A).card ≤ k := by
    suffices ∃ g : ↥(S \ A) → Fin k, Function.Injective g by
      obtain ⟨g,hg⟩ := this
      simpa using Fintype.card_le_of_injective g hg
    have h (i : ↥(S \ A)) : ∃ j, f ⟨i.val,(mem_sdiff.mp i.property).1⟩ = Sum.inl j := by
      obtain ⟨his,hout⟩ := mem_sdiff.mp i.property
      cases eq : f ⟨i.val,his⟩ with
      | inl j => exact ⟨j,rfl⟩
      | inr a =>
        exfalso
        apply hout
        exact mem_filter.mpr ⟨his,his,by simp [e,his,eq]⟩
    choose g hg using h
    refine ⟨g, fun i j eq => Subtype.ext ?_⟩
    exact congrArg (fun t : S => t.val) (inj ((hg i).trans ((congrArg Sum.inl eq).trans (hg j).symm)))
  have h : ∑ i ∈ S \ A, pay i ≤ ∑ _i ∈ S \ A, cap :=
    sum_le_sum fun i hi => maxpay i (mem_sdiff.mp hi).1
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  rw [←sum_sdiff sub,add_comm]
  exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast n) nn))

end Reservations.Manuscript.Sparse
