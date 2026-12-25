import CloudWallParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A valid physical move for each currently printed state yields a
single trajectory, together with a legal rule and the final odd tests. -/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved.MultilevelSchedule
open Finset TSPGap RecursiveTSP.Pricing Paper.Cable
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 11000

variable {n m k : ℕ} {P : Plan (n+1) m} {E : Interleaved P k}
    {D : MultilevelSchedule E} {M : RecursiveTSP.Pricing.Edges (n+1)}
    {i : Fin k} {xs ys : Rows}

def readLabel (n : ℕ) (a : Paper.Flex.Index) : Label (n+1) :=
  s(Fin.ofNat (n+1) a.1,Fin.ofNat (n+1) a.2)

def readState (n : ℕ) (xs : Rows) := ((xs.map (readLabel n)) : Multiset (Label (n+1)))

theorem readState_eq (r : Copies M xs) : readState n xs = M := by
  induction r with
  | nil => rfl
  | @cons M xs u v h ih =>
    change readLabel n (u.val,v.val) ::ₘ readState n xs = _
    simp [readLabel,ih]

def Advances (D : MultilevelSchedule E) (i : Fin k) (xs ys : Rows) :=
  ∀ M, D.Live i.val M → Copies M xs →
    ∃ t : Triple (n+1), D.Move M i t ∧
      Copies (evaluate D M i t ::ₘ M.erase t.1) ys

theorem Advances.uniform (v : D.Advances i xs ys) :
    ∃ t : Triple (n+1), ∀ M, D.Live i.val M → Copies M xs →
      D.Move M i t ∧ Copies (evaluate D M i t ::ₘ M.erase t.1) ys := by
  by_cases existsM : ∃ M, D.Live i.val M ∧ Copies M xs
  · obtain ⟨M,l,r⟩ := existsM
    obtain ⟨t,w,z⟩ := v M l r
    refine ⟨t,?_⟩
    intro G _ q
    have eq := (readState_eq r).symm.trans (readState_eq q)
    subst G
    exact ⟨w,z⟩
  exact ⟨D.step 0 i,fun M l q => (existsM ⟨M,l,q⟩).elim⟩

variable {α : Type} {g : Fin k → α} {step : Rows → α → Rows}

theorem execute (initial : Copies E.core xs)
    (advances : ∀ i cur, D.Advances i cur (step cur (g i))) :
    ∃ (S : D.Rule) (F : Fin k → Label (n+1)),
      seqLegal E S.step F ∧
      Copies (seqCur E S.step F k) (((List.finRange k).map g).foldl step xs) ∧
      ∀ i, Odd (crossings (E.U i) (seqCur E S.step F k +
        copies univ (causalPairs (seqCur E S.step F k) P.a P.b P.U))) := by
  let L := (List.finRange k).map g
  let cur (s : ℕ) := (L.take s).foldl step xs
  choose t cert using fun i => (advances i (cur i.val)).uniform
  let S := D.recorded t
  let B := S.switches.toMixedOrder
  obtain ⟨F,pick⟩ := B.build
  obtain ⟨legal,odd⟩ := B.odd_after_picks pick
  refine ⟨S,F,legal,?_,odd⟩
  have loop (r : ℕ) (le : r ≤ k) : Copies (seqCur E S.step F r) (cur r) := by
    induction r with
    | zero => exact initial
    | succ r ih =>
      let i : Fin k := ⟨r,le⟩
      have saved := ih (by omega)
      let M := seqCur E S.step F i.val
      have live : D.Live i.val M := S.live_at legal i
      obtain ⟨ok,out⟩ := cert i M live saved
      have equal : S.step M i = t i := recorded_eq ok
      have hF : F i = evaluate D M i (t i) := by
        have p := pick i
        change F i = (if Even (crossings (E.U (D.atTest i))
          (M.erase (S.step M i).1 + copies univ (Mixed.ordinary P M).keep))
            then (S.step M i).2.1 else (S.step M i).2.2) at p
        rw [equal,replay_eq_ordinary] at p
        exact p
      have hcur : cur (r+1) = step (cur i.val) (g i) := by
        have lt : r < L.length := by simp [L,show r < k from le]
        have eq : L[r] = g i := by simp [L,i]
        rw [show cur (r+1) = (L.take (r+1)).foldl step xs from rfl,
          List.take_succ_eq_append_getElem lt,List.foldl_append,eq]
        rfl
      change Copies (seqCur E S.step F (i.val+1)) _
      rw [seqCur_succ,hcur,hF,seqOld]
      change Copies (_ ::ₘ M.erase (S.step M i).1) _
      rw [equal]
      exact out
  have final := loop k le_rfl
  have eq : L.take k = L := List.take_of_length_le (by simp [L])
  unfold cur at final
  rw [eq] at final
  exact final

end Reservations.Incidence.Plan.Interleaved.MultilevelSchedule
#print axioms Reservations.Incidence.Plan.Interleaved.MultilevelSchedule.execute
