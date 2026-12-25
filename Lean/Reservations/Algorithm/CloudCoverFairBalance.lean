import CloudCoverFairWorlds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! After at most one pass per nonempty test, every test is
balanced.  The final sample contains at most twice as many worlds
as tests, except for an empty input where one world suffices. -/
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1250000
set_option maxRecDepth 7900

variable {n : ℕ} {T : Rows}

structure Progress (T W : Rows) (k : ℕ) : Prop where
  pos : 0 < W.length
  cap : W.length ≤ 2 * T.length + 1
  balanced : Balanced T W
  mass : W.length * (pending T W).length ≤ T.length
  left : (pending T W).length ≤ T.length - k

theorem initial (T : Rows) : Progress T [[]] 0 := by
  have h : pending T [[]] = T := List.filter_eq_self.mpr fun t _ => by simp [count_empty]
  refine ⟨by simp,by simp,fun t _ => .inl (count_empty t),?_,?_⟩ <;> simp [h]

theorem Progress.next {W : Rows} {k : ℕ} (q : Progress T W k) (v : Valid n T) :
    Progress T (step (n,T) W) (k+1) := by
  by_cases le : W.length ≤ T.length
  · rw [step,if_pos le]
    let x := half n (pending T W)
    have cut : 2 * (pending T (extend n x W)).length ≤ (pending T W).length :=
      shrink v q.pos
    have h := q.left
    have p := q.pos
    refine ⟨?_,?_,Balanced.extend v q.balanced x,?_,?_⟩
    · rw [extend_length]
      omega
    · rw [extend_length]
      omega
    · rw [extend_length,mul_comm 2,mul_assoc]
      exact (Nat.mul_le_mul_left _ cut).trans q.mass
    · change (pending T (extend n x W)).length ≤ T.length - (k+1)
      omega
  rw [step,if_neg le]
  refine ⟨q.pos,q.cap,q.balanced,q.mass,?_⟩
  by_cases hn : 0 < (pending T W).length
  · exact False.elim (le ((Nat.le_mul_of_pos_right _ hn).trans q.mass))
  omega

theorem progress (v : Valid n T) (k : ℕ) :
    Progress T ((step (n,T))^[k] [[]]) k := by
  induction k with
  | zero => exact initial T
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.next v

theorem world_bound (v : Valid n T) :
    0 < (worlds n T).length ∧ (worlds n T).length ≤ 2 * T.length + 1 :=
  ⟨(progress v T.length).pos,(progress v T.length).cap⟩

theorem world_fair (v : Valid n T) (t : Bits) (ht : t ∈ T) :
    2 * count t (worlds n T) = (worlds n T).length := by
  have q : Progress T (worlds n T) T.length := progress v _
  refine (q.balanced t ht).resolve_left ?_
  intro bad
  have h := List.length_pos_of_mem ((pending_mem ..).mpr ⟨ht,bad⟩)
  have h' := q.left
  omega

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.world_fair
#print axioms Reservations.Paper.Fair.world_bound
