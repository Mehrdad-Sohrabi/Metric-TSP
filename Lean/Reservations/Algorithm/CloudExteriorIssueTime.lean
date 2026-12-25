import CloudExteriorIssue
import CloudExteriorBidTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
  Paper.Proposals Paper.Cable
set_option maxHeartbeats 980000
set_option maxRecDepth 7800

abbrev sourceCode := encPair indexCode (encPair nodeCode linksCode)
abbrev jobCode := encPair linksCode (encList sourceCode)
abbrev labCode := encPair encUnary bookEnc
abbrev boardCode := encPair (encPair encUnary (encList encRat)) (encList scoredCode)

def jobs (n : ℕ) (xs : List ℚ) (Z : List Scored) (s : List Bool) :=
  let L := decode n s
  (eligible (n+1) (bids (n+1) L xs Z)).map (job (n+1) L)

attribute [local irreducible] encRat encUnary encList encPair encBool encNat
  bridge outward common eligible bids decode

theorem bin_time : ComputableInPolyTime (id : Pair → Pair) pairEnc indexCode :=
  (unary_to_binary.comp (fst encUnary encUnary)).prod (unary_to_binary.comp (snd encUnary encUnary))

theorem binList_time : ComputableInPolyTime (id : List Pair → List Pair) bookEnc linksCode := by
  simpa only [List.map_id_fun] using ComputableInPolyTime.map bin_time

theorem permit_time :
    ComputableInPolyTime (fun p : Bid × Pair => permit p.1 p.2) (encPair bidEnc pairEnc) encBool := by
  have z := (fst bidEnc pairEnc).snd'
  have e := snd bidEnc pairEnc
  have u := z.snd'.fst'
  have q := common_poly.comp z.snd'.snd'
  exact bool_and' (outward_time u u e) (bool_not.comp
    (bool_and' (outward_time z.fst' u e) (bool_not.comp (bridge_time u q e))))

attribute [local irreducible] permit
theorem issue_time :
    ComputableInPolyTime (fun p : ℕ × Bid => issue p.1 p.2) (encPair encUnary bidEnc) sourceCode := by
  have a := snd encUnary bidEnc
  have edges := filterWith permit_time a (pairs_poly.comp (fst encUnary bidEnc))
  exact (bin_time.comp a.fst').prod (a.snd'.snd'.fst'.prod (binList_time.comp edges))

theorem stay_time :
    ComputableInPolyTime (fun p : List Bid × Pair => stay p.1 p.2)
      (encPair bidsEnc pairEnc) encBool := by
  have e := (id' (encIn:=bidEnc)).fst'
  have marks := (ComputableInPolyTime.map e).comp (fst bidsEnc pairEnc)
  exact bool_not.comp (contains marks (snd bidsEnc pairEnc))

attribute [local irreducible] issue stay
theorem job_time :
    ComputableInPolyTime (fun p : (ℕ × List Pair) × List Bid => job p.1.1 p.1.2 p.2)
      (encPair labCode bidsEnc) jobCode := by
  have z := fst labCode bidsEnc
  have l := snd labCode bidsEnc
  exact (binList_time.comp (filterWith stay_time l z.snd')).prod (mapWith issue_time z.fst' l)

attribute [local irreducible] job
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {Z : α → List Scored}
  {xs : α → List ℚ} {s : α → List Bool}

theorem jobs_time (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (hz : ComputableInPolyTime Z src (encList scoredCode)) (hs : ComputableInPolyTime s src encBits) :
    ComputableInPolyTime (fun i => jobs (n i) (xs i) (Z i) (s i)) src (encList jobCode) := by
  have m := unary_add' hn (const 1)
  have g := decode_time.comp (hn.prod hs)
  exact mapWith job_time (m.prod g) (eligible_time m (bids_time m g hx hz))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.jobs_time
