import CloudSecondMean
import CloudCoverFairReach
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

theorem pivot_xor (D : System I J A) (b c : Fin D.n → Bool) (k : ℕ) :
    pivot D (fun i => b i ^^ c i) k = pivot D b k + pivot D c k := by
  induction k with
  | zero => simp [pivot]
  | succ k ih =>
    by_cases h : k < D.n
    · cases hb : b ⟨k,h⟩ <;> cases hc : c ⟨k,h⟩ <;>
        simp only [pivot,dite_eq_left h,ite_true,hb,hc,Bool.false_xor,Bool.true_xor,Bool.not_true,
          Bool.not_false,Bool.false_eq_true,ite_false,ih]
      · abel
      · abel
      · rw [add_add_add_comm,double_zero,add_zero]
    simp only [pivot,dite_eq_right h,ih]

theorem short_mask {f : Mask A → ℝ} {n : ℕ} (hf : Knows C 0 n (fun z => f z.x)) :
    ∃ L : List (Test J A), L.length ≤ n ∧ (∀ t ∈ L, Valid D 0 t) ∧
      ∀ x y : Mask A, (∀ a, Test.mask a ∈ L → x a = y a) → f x = f y := by
  obtain ⟨L,hl,hv,he⟩ := hf
  refine ⟨L,hl,hv,fun x y hs =>
    he ⟨x,fun _ => false,fun _ => 0⟩ ⟨y,fun _ => false,fun _ => 0⟩ ?_⟩
  intro t ht
  cases t with
  | span a =>
    rw [Bool.eq_iff_iff]
    simp only [Source.read,decide_eq_true_eq]
    exact C.span_eq (Nat.zero_le _) (hv _ ht).2 (by simp) (by simp) (by simp)
  | mask a => simp only [Source.read,hs a ht]
  | _ => rfl

theorem shift_mask {f : Mask A → ℝ} {n : ℕ}
    (hf : Knows C 0 n (fun z => f z.x)) (y : Mask A) :
    Knows C 0 n (fun z => f (z.x + y)) := by
  obtain ⟨L,hl,hv,he⟩ := short_mask hf
  refine ⟨L,hl,hv,fun u v hs => he _ _ ?_⟩
  intro a ha
  specialize hs _ ha
  simp only [Source.read] at hs
  simp only [LinearMap.add_apply]
  rcases binary (u.x a) with e|e <;> rcases binary (v.x a) with t|t <;> simp [e,t] at hs ⊢

theorem FairLaw.mask_eq (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    {f : Mask A → ℝ} {n : ℕ} (hf : Knows C 0 n (fun z => f z.x)) (hn : n ≤ lengthLimit) :
    μ (fun z => f z.x) = D.E 0 f := by
  have inv (b : Fin D.n → Bool) (k : ℕ) :
      μ (fun z => f (z.x + pivot D b k)) = μ (fun z => f z.x) := by
    induction k with
    | zero => simp [pivot]
    | succ k ih =>
      rw [pivot]
      split
      · next hk =>
          split
          · rw [← ih]
            have h := H.mask_flip hk ((shift_mask hf (pivot D b k)).mono (Nat.zero_le _) le_rfl) hn
            simpa only [add_right_comm _ (D.test k),add_assoc] using h.symm
          exact ih
      exact ih
  letI : DecidableEq (Fin D.n) := fun a b => Classical.propDecidable (a=b)
  have avg (x : Mask A) :
      uniform (fun b => f (x + pivot D b D.n)) = D.E 0 f := by
    obtain ⟨L,hl,hv,he⟩ := short_mask hf
    obtain ⟨c,hc⟩ := pivot_covers g x D.n le_rfl
    let σ := fun (b : Fin D.n → Bool) i => c i ^^ b i
    have inv' : Function.Involutive σ := by
      intro b
      funext i
      simp [σ]
    rw [E,pivot_mean D _ le_rfl,uniform,uniform]
    congr 1
    refine Eq.trans ?_ (Equiv.sum_comp inv'.toPerm (fun b => f (pivot D b D.n)))
    apply Finset.sum_congr rfl
    intro b _
    change f _ = f (pivot D (σ b) D.n)
    rw [show σ b = (fun i => c i ^^ b i) from rfl,pivot_xor]
    exact he _ _ (fun a ha => by simp only [LinearMap.add_apply,hc a (Short.below (hv _ ha) hb)])
  have av := congrArg μ (funext (fun z : Outcome J A => avg z.x))
  simp only [uniform,H.div,H.unit] at av
  have es := H.sum univ (fun b z => f (z.x + pivot D b D.n))
  simp only [inv] at es
  exact (uniform_const (K:=Fin D.n) _).symm.trans ((congrArg (· / samples (Fin D.n)) es.symm).trans av)

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.mask_eq



