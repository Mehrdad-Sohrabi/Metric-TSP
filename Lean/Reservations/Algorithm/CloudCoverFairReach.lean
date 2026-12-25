import CloudCoverFairMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every assignment on the rows below the last pivot occurs.
The extension is inductive. At any new height all discrepancies on
rows with that top coincide, so at most one pivot flip is needed. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 8100

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem pivot_insert {k : ℕ} (h : k < D.n) (b : Fin D.n → Bool) (t : Bool) :
    ∃ c : Fin D.n → Bool, pivot D c (k+1) =
      if t then pivot D b k + D.test k else pivot D b k := by
  let i : Fin D.n := ⟨k,h⟩
  by_cases he : b i = t
  · refine ⟨b,?_⟩
    rw [pivot,dite_eq_left h,he]
  refine ⟨Selection.flip i b,?_⟩
  have ht : Selection.flip i b i = t := by
    simp only [Selection.flip,ite_eq_left rfl]
    cases hb : b i <;> cases t <;> simp_all
  rw [pivot,dite_eq_left h,pivot_flip D b i k le_rfl,ht]

theorem pivot_covers (reg : D.Regular) (x : Mask A) (k : ℕ) (h : k ≤ D.n) :
    ∃ b : Fin D.n → Bool, ∀ a, D.Below k a → pivot D b k a = x a := by
  induction k with
  | zero =>
    refine ⟨fun _ => false,fun a ha => ?_⟩
    by_cases hz : a = 0
    · rw [hz,map_zero,map_zero]
    obtain ⟨m,hm⟩ := reg.complete a hz
    exact (zero_ne_one ((ha m (Nat.zero_le _)).symm.trans hm.2)).elim
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
    let y := pivot D b k
    have good (a : A) (ha : D.Below (k+1) a) (hz : D.test k a = 0) : y a = x a := by
      apply hb
      intro l hl
      rcases hl.eq_or_lt with he|ht
      · exact he ▸ hz
      exact ha l ht
    by_cases all : ∀ a, D.Below (k+1) a → y a = x a
    · obtain ⟨c,hc⟩ := pivot_insert h b false
      refine ⟨c,?_⟩
      rw [show pivot D c (k+1) = y from hc]
      exact all
    push Not at all
    obtain ⟨a,ha,no⟩ := all
    have one : D.test k a = 1 := (Parity.binary _).resolve_left (fun z => no (good _ ha z))
    obtain ⟨c,hc⟩ := pivot_insert h b true
    refine ⟨c,?_⟩
    rw [show pivot D c (k+1) = y + D.test k from hc]
    intro z hz
    rw [LinearMap.add_apply]
    rcases Parity.binary (D.test k z) with eq|eq
    · rw [eq,add_zero,good z hz eq]
    have g := good (z+a) (D.below_add hz ha) (by rw [map_add,eq,one,double_zero])
    have delta : y a + 1 = x a := by
      rcases Parity.binary (y a) with ha|ha <;>
        rcases Parity.binary (x a) with he|he <;> simp [ha,he,double_zero] at no ⊢
    rw [map_add,map_add,← delta,add_comm (y a) 1,← add_assoc] at g
    have g' := congrArg (fun m : F => m + 1) (add_right_cancel g)
    rw [add_assoc,double_zero,add_zero] at g'
    rw [eq]
    exact g'

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.pivot_covers
