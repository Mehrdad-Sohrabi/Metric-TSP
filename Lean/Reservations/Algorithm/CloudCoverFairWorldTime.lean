import CloudCoverFairTime
import CloudCoverFairWorlds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Size control holds on every state. New worlds are sublists
of the coordinates. In one pass their total output size is
bounded by a rectangular table of the input dimensions. -/
namespace Reservations.Paper.Fair
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100
abbrev processEnc := encPair seekEnc nodesCode

def table (p : ℕ × Rows) := p.2.map (fun _ => List.range p.1)

theorem table_length (n : ℕ) (T : Rows) :
    (nodesCode (table (n,T))).length = T.length * (2 * (nodeCode (List.range n)).length + 1) := by
  induction T with
  | nil => simp [table,nodesCode,encList_nil]
  | cons a T ih =>
    change (nodesCode (List.range n :: table (n,T))).length = _
    simp only [nodesCode,encList_cons,List.length_append,length_frame,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem bound (p : ℕ × Rows) (W : Rows) :
    (nodesCode (step p W)).length ≤ (nodesCode W).length + (nodesCode (table p)).length := by
  obtain ⟨n,T⟩ := p
  simp only [step]
  split
  case isFalse => exact Nat.le_add_right _ _
  case isTrue h =>
    simp only [extend,nodesCode,encList_append,List.length_append]
    apply Nat.add_le_add_left
    rw [show encList nodeCode = nodesCode from rfl,table_length]
    refine (length_encList_le nodeCode _ (b:=(nodeCode (List.range n)).length) ?_).trans ?_
    · rintro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact length_encList_sublist encNat (List.filter_sublist (l:=List.range n))
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ h

section
attribute [local irreducible] encUnary encNat encList encPair hit half xorBits

theorem pending_poly :
    ComputableInPolyTime (fun p : Rows × Rows => pending p.1 p.2)
      (encPair nodesCode nodesCode) nodesCode := by
  have s := snd nodeCode nodeCode
  have t := fst nodeCode nodeCode
  have h := filterWith (hit_poly.comp (s.prod t)) (snd nodesCode nodeCode)
    (fst nodesCode nodeCode)
  have check := beq ((length_list nodeCode).comp h) (const 0)
  exact filterWith check (snd nodesCode nodesCode) (fst nodesCode nodesCode)

attribute [local irreducible] pending

theorem step_poly :
    ComputableInPolyTime (fun p : (ℕ × Rows) × Rows => step p.1 p.2)
      processEnc nodesCode := by
  have p := fst seekEnc nodesCode
  have w := snd seekEnc nodesCode
  have x := half_poly.comp (p.fst'.prod (pending_poly.comp (p.snd'.prod w)))
  have more := mapWith xorBits_poly (p.fst'.prod x) w
  have l := length_list nodeCode
  apply (ite_decide (unary_lt' (l.comp p.snd') (l.comp w)) w
    ((listAppend nodeCode).comp (w.prod more))).of_enc_eq
  rintro ⟨⟨n,T⟩,W⟩
  by_cases h : W.length ≤ T.length
  · simp only [step,h,if_true,Function.comp_apply,Nat.not_lt.mpr h,if_false]
    rfl
  simp only [step,h,if_false,Function.comp_apply,Nat.lt_of_not_ge h,if_true]

theorem table_poly : ComputableInPolyTime table seekEnc nodesCode :=
  mapWith (binary_range.comp (fst encUnary nodeCode))
    (fst encUnary nodesCode) (snd encUnary nodesCode)

theorem worlds_poly :
    ComputableInPolyTime (fun p : ℕ × Rows => worlds p.1 p.2) seekEnc nodesCode := by
  exact iterateWithInput_of_bounded_growth (step:=step)
    ((length_list nodeCode).comp (snd encUnary nodesCode)) (const [[]]) step_poly
    (growth:=fun p => (nodesCode (table p)).length)
    ⟨table_poly.polyBounded_length,bound⟩

end
end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.worlds_poly
