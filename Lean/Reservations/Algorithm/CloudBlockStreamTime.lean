import CloudBlockPlayed
import CloudJointParityTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time for the descending list scan. Each job prints
a number of bits bounded in terms of the job alone. Prior labels
are only read to perform parity tests. -/
namespace Reservations.Paper.Basis
open Cable Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 8400

abbrev testCode := encPair indexCode (encPair nodeCode linksCode)
abbrev slipCode := encPair linksCode (encList testCode)

section
attribute [local irreducible] encUnary encList encNat encPair

variable {α : Type} {e : α ↪ List Bool} {f g : α → Rows → Slip}

def Limited (e : α ↪ List Bool) (f : α → Rows → Slip) : Prop :=
  ∃ b : α → ℕ, PolyBounded (fun a => (e a).length) b ∧
    ∀ a es, (slipCode (f a es)).length ≤ b a

theorem join_size (u v : Slip) :
    (slipCode (u.join v)).length ≤ (slipCode u).length + (slipCode v).length := by
  simp only [slipCode,linksCode,length_encPair,Slip.join,encList_append,List.length_append]
  omega

theorem join_time : ComputableInPolyTime (fun p : Slip × Slip => p.1.join p.2)
    (encPair slipCode slipCode) slipCode := by
  have a := fst slipCode slipCode
  have b := snd slipCode slipCode
  exact ((listAppend indexCode).comp (a.fst'.prod b.fst')).prod
    ((listAppend testCode).comp (a.snd'.prod b.snd'))

theorem serve_time (hf : ComputableInPolyTime (fun p : α × Rows => f p.1 p.2)
    (encPair e linksCode) slipCode)
    (hg : ComputableInPolyTime (fun p : α × Rows => g p.1 p.2) (encPair e linksCode) slipCode) :
    ComputableInPolyTime (fun p : α × Rows => serve f g p.1 p.2)
      (encPair e linksCode) slipCode := by
  have rows := (listAppend indexCode).comp ((snd e linksCode).prod hf.fst')
  exact join_time.comp (hf.prod (hg.comp ((fst e linksCode).prod rows)))

theorem Limited.serve (hf : Limited e f) (hg : Limited e g) : Limited e (serve f g) := by
  obtain ⟨b,hb,hf⟩ := hf
  obtain ⟨c,hc,hg⟩ := hg
  exact ⟨_,hb.add hc,fun a es => (join_size _ _).trans (Nat.add_le_add (hf a es) (hg a _))⟩

theorem stream_time (hf : ComputableInPolyTime (fun p : α × Rows => f p.1 p.2)
    (encPair e linksCode) slipCode) (hb : Limited e f) :
    ComputableInPolyTime (stream f) (encList e) slipCode := by
  obtain ⟨b,hb,hsize⟩ := hb
  obtain ⟨c,d,h⟩ := hb.exists_le
  let growth := fun x : List α => c * ((encList e x).length + 1) ^ d
  have poly : PolyBounded (fun x => (encList e x).length) growth :=
    (PolyBounded.const c).mul ((PolyBounded.self.add (.const 1)).pow d)
  have s := (fst (encPair encBool slipCode) e).snd'
  have t := snd (encPair encBool slipCode) e
  have time := join_time.comp (s.prod (hf.comp (t.prod s.fst')))
  refine foldlWith_of_bounded_growth (step:=fun (_ : Bool) (u : Slip) (a : α) => u.join (f a u.1))
    (const false) id' (const (([],[]) : Slip)) time poly ?_
  intro x state a ha
  refine (join_size _ _).trans (Nat.add_le_add_left
    ((hsize _ _).trans ((h a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))) _)
  have w := length_encList_sublist e (List.singleton_sublist.mpr ha)
  simp only [encList_cons,List.length_append,length_frame,encList_nil,List.length_nil] at w
  omega

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.stream_time
