import CloudExteriorSweep
import CloudExteriorStream
import CloudExteriorShift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial-time closure under the complete adaptive sweep. The
bound on each new cell is unconditional, even off the LP domain. -/
noncomputable section
namespace Reservations.Exterior.Code
open Exchange Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1900000
set_option maxRecDepth 9600

abbrev sweepEnc := encPair singleEnc encBits
abbrev stackEnc := encList bundleEnc

attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
  preferred decode replay stock freshList bucketLines scheduled
variable {counter : Counter} (time : ComputableInPolyTime counter counterEnc encIntBin)
    (nine : Bool)

include time in
theorem sweep_advance_time :
    ComputableInPolyTime
      (fun p : ((Single × List Bool) × List Bundle) × Item =>
        advance counter nine p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair sweepEnc stackEnc) itemEnc) stackEnc := by
  have u := fst (encPair sweepEnc stackEnc) itemEnc
  have v := snd (encPair sweepEnc stackEnc) itemEnc
  have g := u.fst'.fst'
  have s := u.fst'.snd'
  have b := u.snd'
  have a := preferred_time time nine g s (freshList_time b) v.snd' v.fst'
  have book := decode_time.comp (g.fst'.fst'.prod s)
  have pat := replay_time g.fst'.fst' g.snd'.fst' book b v.fst'.snd'.fst' a.snd'.fst'
  have item := v.fst'.prod (a.prod pat)
  exact a.fst'.ite ((cons bundleEnc).comp (item.prod b)) b

include time in
theorem sweep_time :
    ComputableInPolyTime (fun p : Single × List Bool => sweep counter nine p.1 p.2)
      sweepEnc stackEnc := by
  have source := id' (encIn:=sweepEnc)
  have m := unary_add' source.fst'.fst'.fst' (const 1)
  have jobs := scheduled_time (bucketLines_time m source.fst'.snd'.snd')
  have j := fst sweepEnc itemEnc
  have all := flatMapWith (stock_time (m.comp j) (snd sweepEnc itemEnc).fst') source jobs
  refine foldlWith_of_bounded_growth (step:=fun p => advance counter nine p.1 p.2)
    source jobs (const []) (sweep_advance_time time nine) all.polyBounded_length ?_
  intro p A r hr
  let a := preferred counter nine p.1 p.2 (freshList A) r.2 r.1
  let book := decode p.1.1.1 p.2
  let b := writeBundle p.1.1.1 p.1.2.1 book A r.1 a
  let J := scheduled (bucketLines (p.1.1.1+1) p.1.2.2)
  let full := J.flatMap fun t => stock (p.1.1.1+1) t.1
  have hb : b ∈ full := List.mem_flatMap.mpr
    ⟨r,hr,stocked counter nine p.1 p.2 (freshList A) r.2 r.1 _⟩
  have le := length_encList_sublist bundleEnc (List.singleton_sublist.mpr hb)
  change (stackEnc (if a.1 then b::A else A)).length ≤
    (stackEnc A).length + (stackEnc full).length
  split
  · simp only [stackEnc,encList_cons,List.length_append,length_frame,
      encList_nil,List.length_nil] at le ⊢
    omega
  exact Nat.le_add_right _ _

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.sweep_advance_time
#print axioms Reservations.Exterior.Code.sweep_time
