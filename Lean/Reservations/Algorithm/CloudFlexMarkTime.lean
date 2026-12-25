import CloudFlexMarkScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial implementation of the marker selection scan -/
namespace Reservations.Paper.Cable.Fresh
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 9900
abbrev stripCode := encPair encNat (encPair linksCode nodeCode)
abbrev cacheCode := encList stripCode
abbrev scanCode := encPair cacheCode stripCode
abbrev poolCode := encPair encUnary cacheCode
abbrev taskCode := encPair poolCode stripCode
abbrev taskAtCode := encPair poolCode encNat
abbrev pickCode := encPair stripCode linksCode

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool hit indices

theorem passed_poly : ComputableInPolyTime
    (fun p : (ℕ × Index) × Strip => passed p.1.1 p.1.2 p.2)
    (encPair (encPair encNat indexCode) stripCode) encBool := by
  have h := fst (encPair encNat indexCode) stripCode
  have t := snd (encPair encNat indexCode) stripCode
  exact bool_and' (binary_lt' t.fst' h.fst') (contains t.snd'.fst' h.snd')

theorem allowed_poly : ComputableInPolyTime
    (fun p : (Cache × Strip) × Index => allowed p.1.1 p.1.2 p.2)
    (encPair scanCode indexCode) encBool := by
  have h := fst scanCode indexCode
  have e := snd scanCode indexCode
  have hits := filterWith passed_poly (h.snd'.fst'.prod e) h.fst'
  exact bool_and' (contains h.snd'.snd'.fst' e) ((listIsEmpty' stripCode).comp hits)

attribute [local irreducible] allowed

theorem choices_poly : ComputableInPolyTime
    (fun p : (ℕ × Cache) × Strip => choices p.1.1 p.1.2 p.2) taskCode linksCode := by
  have h := fst poolCode stripCode
  exact filterWith allowed_poly (h.snd'.prod (snd poolCode stripCode)) (indices_poly.comp h.fst')

theorem unspent_poly : ComputableInPolyTime
    (fun p : (ℕ × Cache) × Strip => unspent p.1.1 p.1.2 p.2) taskCode encBool :=
  bool_not.comp ((listIsEmpty' indexCode).comp choices_poly)

theorem selected_poly : ComputableInPolyTime
    (fun p : ℕ × Cache => selected p.1 p.2) poolCode nodeCode :=
  (ComputableInPolyTime.map (fst encNat (encPair linksCode nodeCode))).comp
    (filterWith unspent_poly id' (snd encUnary cacheCode))

theorem first_poly : ComputableInPolyTime
    (fun p : Strip × Rows => first p.1 p.2) pickCode indexCode := by
  have r := snd stripCode linksCode
  have endSet := (fst stripCode linksCode).snd'.snd'
  have good := filterWith hit_poly endSet r
  exact listGetD_binary (encA:=indexCode) default
    ((listAppend indexCode).comp (good.prod r)) (const 0)

attribute [local irreducible] choices first

theorem chooseAt_poly : ComputableInPolyTime
    (fun p : (ℕ × Cache) × Strip => chooseAt p.1.1 p.1.2 p.2)
    taskCode indexCode :=
  first_poly.comp ((snd poolCode stripCode).prod choices_poly)

theorem lookup_poly : ComputableInPolyTime
    (fun p : Cache × ℕ => lookup p.1 p.2) (encPair cacheCode encNat) stripCode := by
  have ok := decide_eq' (snd encNat stripCode).fst' (fst encNat stripCode)
  have l := filterWith ok (snd cacheCode encNat) (fst cacheCode encNat)
  exact listGetD_binary (encA:=stripCode) default l (const 0)

attribute [local irreducible] chooseAt lookup

theorem winner_poly : ComputableInPolyTime
    (fun p : (ℕ × Cache) × ℕ => winner p.1.1 p.1.2 p.2)
    taskAtCode indexCode := by
  have x := fst poolCode encNat
  exact chooseAt_poly.comp (x.prod (lookup_poly.comp (x.snd'.prod (snd poolCode encNat))))

theorem displaced_poly : ComputableInPolyTime
    (fun p : (ℕ × Cache) × ℕ => displaced p.1.1 p.2 p.1.2)
    (encPair poolCode encUnary) linksCode :=
  mapWith winner_poly (fst poolCode encUnary) (binary_range.comp (snd poolCode encUnary))

end
end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.selected_poly
#print axioms Reservations.Paper.Cable.Fresh.displaced_poly

