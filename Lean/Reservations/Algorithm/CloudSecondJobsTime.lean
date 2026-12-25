import CloudSecondJobs
import CloudSecondProbesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Computing the list of choices and the split operation on a weighted
sample, including the optional witnesses with probabilities 5/16. -/
namespace Reservations.Paper.Fair.Search.Select
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2100000
set_option maxRecDepth 11200

abbrev jobEnc := encPair tagEnc encNat
abbrev jobsEnc := encList jobEnc
abbrev foldEnc := encPair (encPair contextEnc poolEnc) jobEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
    firstCode leading compress

theorem ownerJobs_poly : ComputableInPolyTime ownerJobs ownEnc jobsEnc := by
  have i := (id' (encIn:=ownEnc)).fst'.fst'
  have j := fun b c => (const (encOut:=tagEnc) (b,c)).prod i
  have l := (cons jobEnc).comp ((j true false).prod (const []))
  have r := (cons jobEnc).comp ((j false true).prod l)
  exact (cons jobEnc).comp ((j false false).prod r)

attribute [local irreducible] ownerJobs

theorem roundJobs_poly :
    ComputableInPolyTime (fun x : Book × ℕ => roundJobs x.1 x.2) (encPair bookEnc encNat)
      jobsEnc := by
  have k := snd bookEnc encNat
  have xs := (fst bookEnc encNat).snd'.fst'.snd'
  have h := leading_poly.comp ((fst encNat ownEnc).prod (snd encNat ownEnc).snd'.fst'.snd'.fst')
  have a := firstCode_time (filterWith h k xs)
  have o := ComputableInPolyTime.ite a.fst' (ownerJobs_poly.comp a.snd') (const [])
  have l := (cons jobEnc).comp (((const (true,true)).prod k).prod (const []))
  exact (listAppend jobEnc).comp (o.prod l)

attribute [local irreducible] roundJobs

theorem jobs_poly : ComputableInPolyTime jobs bookEnc jobsEnc := by
  have p := id' (encIn:=bookEnc)
  have n := unary_sub' p.fst'.fst' ((length_list ownEnc).comp p.snd'.fst'.snd')
  exact flatMapWith roundJobs_poly p (binary_range.comp n)

theorem overwrite_time {α β : Type} [BEq β] [LawfulBEq β] {src : α ↪ List Bool}
    {e : β ↪ List Bool} {x : α → β} {b : α → Bool} {v : α → List β}
    (hx : ComputableInPolyTime x src e) (hb : ComputableInPolyTime b src encBool)
    (hv : ComputableInPolyTime v src (encList e)) :
    ComputableInPolyTime (fun a => overwrite (x a) (b a) (v a)) src (encList e) := by
  have t := bool_not.comp (beq (snd e e) (fst e e))
  have w := filterWith t hx hv
  exact ComputableInPolyTime.ite hb ((cons e).comp (hx.prod w)) w

attribute [local irreducible] overwrite

theorem toggle_time {α : Type} {src : α ↪ List Bool} {i : α → ℕ}
    {b : α → Bool} {v : α → Bits}
    (hi : ComputableInPolyTime i src encNat) (hb : ComputableInPolyTime b src encBool)
    (hv : ComputableInPolyTime v src nodeCode) :
    ComputableInPolyTime (fun a => toggle (i a) (b a) (v a)) src nodeCode :=
  ComputableInPolyTime.ite hb (overwrite_time hi (bool_not.comp (contains hv hi)) hv) hv

attribute [local irreducible] toggle

theorem operate_poly (b : Bool) :
    ComputableInPolyTime (fun t : Job × SeedMass => operate t.1 b t.2.1)
      (encPair jobEnc seedMassEnc) seedEnc := by
  have a := fst jobEnc seedMassEnc
  have s := (snd jobEnc seedMassEnc).fst'
  have v := toggle_time a.snd' (const b) s.snd'.fst'
  have d := toggle_time a.snd' (const b) s.snd'.snd'
  have f := overwrite_time (a.snd'.prod a.fst'.snd') (const b) s.fst'
  exact ComputableInPolyTime.ite a.fst'.fst' (ComputableInPolyTime.ite a.fst'.snd'
    (s.fst'.prod (v.prod s.snd'.snd')) (s.fst'.prod (s.snd'.fst'.prod d))) (f.prod s.snd')

theorem copies_poly (b : Bool) :
    ComputableInPolyTime (fun a => copies a b) jobEnc encNat :=
  ComputableInPolyTime.ite (id' (encIn:=jobEnc)).fst'.fst' (const 1) (const (if b then 5 else 11))

attribute [local irreducible] operate copies

theorem duplicate_poly :
    ComputableInPolyTime (fun t : Job × SeedMass => duplicate t.1 t.2)
      (encPair jobEnc seedMassEnc) poolEnc := by
  have a := fst jobEnc seedMassEnc
  have m := (snd jobEnc seedMassEnc).snd'
  have t := fun b => (operate_poly b).prod (binary_mul' ((copies_poly b).comp a) m)
  exact (cons seedMassEnc).comp ((t false).prod ((cons seedMassEnc).comp ((t true).prod (const []))))

attribute [local irreducible] duplicate

theorem process_poly {f : Compression} (hf : CompressionPoly f) :
    ComputableInPolyTime (fun t : (((Book × Reduction) × Matrix) × Pool) × Job =>
      process f t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2) foldEnc poolEnc := by
  have p := fst (encPair contextEnc poolEnc) jobEnc
  have l := flatMapWith duplicate_poly (snd (encPair contextEnc poolEnc) jobEnc) p.snd'
  exact (compress_poly hf).comp (p.fst'.prod l)

end
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.jobs_poly
#print axioms Reservations.Paper.Fair.Search.Select.process_poly
