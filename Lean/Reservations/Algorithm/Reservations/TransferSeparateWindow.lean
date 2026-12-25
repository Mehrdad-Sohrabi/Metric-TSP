import Reservations.TransferSeparateGeometry

/-!
# Conditional mean on the two donor panels
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

structure Window (q : D.SinglePair j) where
  reg : D.Regular
  hh : D.Distinct
  hpc : ¬D.pairedChild j
  b : Bool
  C : Bool
  z : Bool

def Free (q : D.SinglePair j) (k : J) := k ≠ q.k ∧ k ≠ j ∧ k ≠ q.i

theorem freeBelow {k : J} (h : D.ht k < D.ht q.i) : Free q k := by
  exact ⟨fun e => (h.trans q.earlier).ne (congrArg D.ht e),
    fun e => ((h.trans q.earlier).trans q.below).ne (congrArg D.ht e),
    fun e => h.ne (congrArg D.ht e)⟩

theorem Frame.freeUpper (g : Frame q) (hh : D.Distinct) : Free q g.p.k :=
  ⟨fun e => g.belowK.ne (congrArg D.ht e),
   fun e => (g.belowK.trans q.below).ne (congrArg D.ht e),g.slotSide hh⟩

theorem Frame.freeLower (g : Frame q) (hh : D.Distinct) : Free q g.p.i :=
  ⟨fun e => (g.p.earlier.trans g.belowK).ne (congrArg D.ht e),
   fun e => (g.p.earlier.trans (g.belowK.trans q.below)).ne (congrArg D.ht e),g.otherI hh⟩

namespace Window
variable [Fintype J] (U : Window q)
def key := if U.z then 55 else 33
def pos := if U.z then !U.C else false
def mu (f : Draw J A) := 32 * D.stageMean j U.b U.C U.pos
  (fun x s => (Profile.single q).event U.key x s * f x s)
def coeff (a : A) := U.mu (fun x _ => char a x)

theorem keys : U.key = 55 ∨ U.key = 33 := by unfold key;split <;> simp
theorem keySet : U.key ∈ ({16,61,55,66,33,44} : Finset ℕ) := by
  rcases U.keys with h|h <;> simp [h]

theorem const (t : ℝ) : U.mu (fun _ _ => t) = t := by
  have fr : D.stageMean j U.b U.C U.pos ((Profile.single q).event U.key) = 1/32 :=
    (Profile.single q).type1_freq U.reg U.hh (code_single q U.hpc) U.b U.C U.pos U.key
      (by rcases U.keys with h|h <;> rw [h] <;> decide)
  unfold mu
  simp only [mul_comm _ t,D.stage_mul,fr]
  ring

theorem plus (f h : Draw J A) : U.mu (fun x s => f x s + h x s) = U.mu f + U.mu h := by
  simp only [mu,mul_add,D.stage_add]
theorem minus (f h : Draw J A) : U.mu (fun x s => f x s - h x s) = U.mu f - U.mu h := by
  simp only [mu,mul_sub,D.stage_sub]
theorem times (t : ℝ) (f : Draw J A) : U.mu (fun x s => t * f x s) = t * U.mu f := by
  unfold mu
  simp only [mul_left_comm ((Profile.single q).event U.key _ _) t]
  rw [D.stage_mul,mul_left_comm]

theorem mono {f h : Draw J A}
    (a : ∀ x s, ((Profile.single q).item x s).key = U.key → f x s ≤ h x s) :
    U.mu f ≤ U.mu h := by
  unfold mu
  refine mul_le_mul_of_nonneg_left (D.stage_mono _ _ _ _ ?_) (by norm_num)
  intro x s
  by_cases e : ((Profile.single q).item x s).key = U.key
  · exact mul_le_mul_of_nonneg_left (a x s e) (ind_nonneg _)
  simp [Profile.event,ind,e]

theorem average (free : Free q k) (b : Bool) (f : Draw J A) :
    U.mu (avg k b f) = U.mu f := by
  let F : Draw J A := fun x s => D.stage j U.b U.C U.pos x s *
    ((Profile.single q).event U.key x s * f x s)
  have e (x : Mask A) (s : J → Bool) (t : Bool) :
      F x (writeBit k b t s) =
        D.stage j U.b U.C U.pos x s * ((Profile.single q).event U.key x s *
          f x (writeBit k b t s)) := by
    have t' : (writeBit k b t s) ∘ ![q.k,j,q.i] = s ∘ ![q.k,j,q.i] := by
      funext i
      fin_cases i
      · exact readOther free.1.symm _ _ _
      · exact readOther free.2.1.symm _ _ _
      · exact readOther free.2.2.symm _ _ _
    unfold F pos key
    rw [← mul_assoc,← mul_assoc,stage_donor_split U.hh,stage_donor_split U.hh,t']
  have p : (fun x s => D.stage j U.b U.C U.pos x s *
        ((Profile.single q).event U.key x s * avg k b f x s)) =
      avg k b F := by
    funext x s
    simp only [avg,e]
    ring
  unfold mu stageMean
  rw [p,mean_avg]

theorem one : U.coeff 0 = 1 := by simp only [coeff,char_zero,U.const]

end Window

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Window.average
