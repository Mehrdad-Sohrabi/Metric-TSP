import CloudBlockOpening
import CloudBlockStreamTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Complexity of the opening scan, including malformed inputs.
Each job emits the listed side links, one link, and one test. -/
namespace Reservations.Paper.Basis.Pairs
open Cable Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 8400

abbrev formCode := encPair indexCode testCode
abbrev ticketCode := encPair linksCode (encPair formCode formCode)
abbrev ticketsCode := encList ticketCode
abbrev workCode := encPair ticketsCode linksCode

def perform (es : Rows) (state : Slip) (t : Ticket) : Slip :=
  state.join (issue t (es ++ state.1))

theorem perform_eq (es : Rows) (ts : List Ticket) (state : Slip) :
    ts.foldl (perform es) state = state.join (printFirst ts (es ++ state.1)) := by
  induction ts generalizing state with
  | nil => simp [printFirst,Slip.join]
  | cons t ts ih =>
    rw [List.foldl_cons,ih,printFirst]
    simp only [perform,Slip.join,List.append_assoc]

theorem run_eq (es : Rows) (ts : List Ticket) :
    ts.foldl (perform es) ([],[]) = printFirst ts es := by
  rw [perform_eq]
  simp [Slip.join]

section
attribute [local irreducible] encUnary encList encNat encPair

theorem pick_time :
    ComputableInPolyTime (fun p : Ticket × Rows => pick p.1 p.2)
      (encPair ticketCode linksCode) formCode := by
  have t := (fst ticketCode linksCode).snd'
  have q := odd_poly.comp (t.fst'.snd'.snd'.fst'.prod (snd ticketCode linksCode))
  exact ite' q t.snd' t.fst'

theorem issue_time :
    ComputableInPolyTime (fun p : Ticket × Rows => issue p.1 p.2)
      (encPair ticketCode linksCode) slipCode := by
  have t := fst ticketCode linksCode
  have f := pick_time.comp (t.prod ((listAppend indexCode).comp
    ((snd ticketCode linksCode).prod t.fst')))
  have one := (cons indexCode).comp (f.fst'.prod (const []))
  exact ((listAppend indexCode).comp (t.fst'.prod one)).prod
    ((cons testCode).comp (f.snd'.prod (const [])))

theorem perform_time :
    ComputableInPolyTime (fun p : (Rows × Slip) × Ticket => perform p.1.1 p.1.2 p.2)
      (encPair (encPair linksCode slipCode) ticketCode) slipCode := by
  have x := fst (encPair linksCode slipCode) ticketCode
  have es := (listAppend indexCode).comp (x.fst'.prod x.snd'.fst')
  have f := issue_time.comp ((snd (encPair linksCode slipCode) ticketCode).prod es)
  exact join_time.comp (x.snd'.prod f)

theorem issue_bound (t : Ticket) (es : Rows) :
    (slipCode (issue t es)).length ≤ 8 * (ticketCode t).length := by
  simp only [issue,pick,slipCode,ticketCode,linksCode,formCode,length_encPair,
    encList_append,encList_cons,List.length_append,length_frame,encList_nil,List.length_nil]
  split <;> omega

theorem size_bound (ts : List Ticket) (es : Rows) :
    (slipCode (printFirst ts es)).length ≤ 8 * (ticketsCode ts).length + 8 := by
  induction ts generalizing es with
  | nil =>
    simp only [printFirst,slipCode,ticketsCode,linksCode,length_encPair,encList_nil,List.length_nil]
    omega
  | cons t ts ih =>
    rw [printFirst]
    refine (join_size _ _).trans ?_
    have a := issue_bound t es
    have b := ih (es ++ (issue t es).1)
    simp only [ticketsCode,encList_cons,List.length_append,length_frame] at b ⊢
    omega

theorem printFirst_limited : Limited ticketsCode printFirst :=
  ⟨_,((PolyBounded.const 8).mul PolyBounded.self).add (.const 8),size_bound⟩

theorem printFirst_time :
    ComputableInPolyTime (fun p : List Ticket × Rows => printFirst p.1 p.2)
      workCode slipCode := by
  have jobs := fst ticketsCode linksCode
  have b := (PolyBounded.const 8).mul jobs.polyBounded_length
  simp_rw [← run_eq]
  refine foldlWith_of_bounded_growth (step:=perform) (snd ticketsCode linksCode) jobs
    (const (([],[]) : Slip)) perform_time b ?_
  intro p state t ht
  refine (join_size _ _).trans (Nat.add_le_add_left
    ((issue_bound _ _).trans (Nat.mul_le_mul_left _ ?_)) _)
  have w := length_encList_sublist ticketCode (List.singleton_sublist.mpr ht)
  simp only [ticketsCode,encList_cons,List.length_append,length_frame,encList_nil,List.length_nil] at w ⊢
  omega

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.printFirst_time
#print axioms Reservations.Paper.Basis.Pairs.printFirst_limited
