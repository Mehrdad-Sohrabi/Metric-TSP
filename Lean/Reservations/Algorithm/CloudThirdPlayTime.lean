import CloudThirdPlay
import CloudSecondQuotientTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time for the rational four-way choice and the complete third pass

Each bit set after a move either retains its old representation or is a
sublist of the range of the input width. This gives a growth bound even
on malformed books and arbitrary states of the fold.
-/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000

abbrev raterEnc := encPair (encPair bookEnc encUnary) probeEnc
abbrev turnEnc := encPair (encPair bookEnc probeEnc) encUnary

def RateTime (f : Rater) : Prop :=
  ComputableInPolyTime (fun p : (Book × ℕ) × Record => f p.1.1 p.1.2 p.2) raterEnc encRat

private theorem selected_turn (f : Rater) (p : Book) (z : Record) (k : ℕ) :
    ∃ a b, advance f p z k = alter p z k a b := by
  unfold advance
  dsimp only
  rcases cheaper_either f p (k+1)
    (cheaper f p (k+1) (alter p z k false false) (alter p z k false true))
    (cheaper f p (k+1) (alter p z k true false) (alter p z k true true)) with e|e
  · rw [e]
    rcases cheaper_either f p (k+1) (alter p z k false false) (alter p z k false true) with l|r
    · exact ⟨false,false,l⟩
    exact ⟨false,true,r⟩
  rw [e]
  rcases cheaper_either f p (k+1) (alter p z k true false) (alter p z k true true) with l|r
  · exact ⟨true,false,l⟩
  exact ⟨true,true,r⟩

private theorem turn_growth (f : Rater) (p : Book) (z : Record) (k : ℕ) :
    (probeEnc (advance f p z k)).length ≤ (probeEnc z).length +
      (probeEnc (List.range p.1.1,List.range p.1.1)).length := by
  obtain ⟨a,b,eq⟩ := selected_turn f p z k
  have sub (u v : Bits) :
      (nodeCode (xorBits p.1.1 u v)).length ≤ (nodeCode (List.range p.1.1)).length := by
    exact length_encList_sublist encNat List.filter_sublist
  have left := sub z.1 [k]
  have right := sub z.2 (coinSet p k)
  rw [eq]
  cases a <;> cases b <;> simp only [alter,Bool.false_eq_true,ite_true,ite_false,
    probeEnc,length_encPair] <;> omega

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair leading xorBits
variable {f : Rater} {α : Type} {src : α ↪ List Bool} {p : α → Book} {k : α → ℕ}
    {z w : α → Record}

theorem coinSet_time (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encNat) :
    ComputableInPolyTime (fun x => coinSet (p x) (k x)) src nodeCode := by
  have u := fst encNat ownEnc
  have a := snd encNat ownEnc
  have test := leading_poly.comp (u.prod a.snd'.fst'.snd'.fst')
  have xs := filterWith test hk hp.snd'.fst'.snd'
  exact (ComputableInPolyTime.map (id' (encIn:=ownEnc)).fst'.fst').comp xs

attribute [local irreducible] coinSet

theorem alter_time (a b : Bool) (hp : ComputableInPolyTime p src bookEnc)
    (hz : ComputableInPolyTime z src probeEnc) (hk : ComputableInPolyTime k src encNat) :
    ComputableInPolyTime (fun x => alter (p x) (z x) (k x) a b) src probeEnc := by
  have xs := (cons encNat).comp (hk.prod (const []))
  have i := xorBits_poly.comp ((hp.fst'.fst'.prod hz.fst').prod xs)
  have j := xorBits_poly.comp ((hp.fst'.fst'.prod hz.snd').prod (coinSet_time hp hk))
  exact (ComputableInPolyTime.ite (const (encOut:=encBool) a) i hz.fst').prod (ComputableInPolyTime.ite (const (encOut:=encBool) b) j hz.snd')

theorem cheaper_time (hf : RateTime f) (hp : ComputableInPolyTime p src bookEnc)
    (hk : ComputableInPolyTime k src encUnary) (hz : ComputableInPolyTime z src probeEnc)
    (hw : ComputableInPolyTime w src probeEnc) :
    ComputableInPolyTime (fun x => cheaper f (p x) (k x) (z x) (w x)) src probeEnc := by
  unfold RateTime at hf
  have s := hp.prod hk
  exact ComputableInPolyTime.ite (rat_lt' (hf.comp (s.prod hz)) (hf.comp (s.prod hw))) hz hw

attribute [local irreducible] alter cheaper

theorem advance_time (hf : RateTime f) :
    ComputableInPolyTime (fun t : (Book × Record) × ℕ => advance f t.1.1 t.1.2 t.2)
      turnEnc probeEnc := by
  have q := fst (encPair bookEnc probeEnc) encUnary
  have t := snd (encPair bookEnc probeEnc) encUnary
  have a := fun b c => alter_time b c q.fst' q.snd' (unary_to_binary.comp t)
  have k := unary_add' t (const 1)
  have low := cheaper_time hf q.fst' k (a false false) (a false true)
  have high := cheaper_time hf q.fst' k (a true false) (a true true)
  exact cheaper_time hf q.fst' k low high

attribute [local irreducible] advance

theorem solveTo_time (hf : RateTime f) :
    ComputableInPolyTime (fun q : Book × ℕ => solveTo f q.1 q.2)
      (encPair bookEnc encUnary) probeEnc := by
  have a := fst bookEnc encUnary
  have xs := binary_range.comp a.fst'.fst'
  refine foldlWith_of_bounded_growth (step:=advance f) a
    (ComputableInPolyTime.range.comp (snd bookEnc encUnary)) (const ([],[]))
    (advance_time hf) (xs.prod xs).polyBounded_length ?_
  intro t z k _
  exact turn_growth f t.1 z k

attribute [local irreducible] solveTo clearTrials

theorem runWith_poly (hf : RateTime f) {solve : JoinSolver}
    (hs : ComputableInPolyTime solve simpleEnc linksCode) :
    ComputableInPolyTime (runWith f solve) bookEnc nodesCode := by
  have z := solveTo_time hf
  have one := (clearTrials_poly hs).comp (((fst bookEnc encUnary).prod z.fst').prod z.snd')
  have n := unary_add' (id' (encIn:=bookEnc)).fst'.fst' (const 1)
  exact flatMapWith one id' (ComputableInPolyTime.range.comp n)
end

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.runWith_poly
