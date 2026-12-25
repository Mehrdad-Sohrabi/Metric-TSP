import CloudJointMarkerBuildTime
import CloudJointKitTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Removing ordinary links and all displaced labels from the original tree -/
namespace Reservations.Paper.Cable
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 900000
set_option maxRecDepth 10100

def mirror (g : Rows) : Rows := g ++ g.map Prod.swap

def prune (tree : Rows) (dropped : Rows) := keepBase tree (mirror dropped)

theorem Copies.mirror {n : ℕ} {H : Multiset (Label n)} {l : Rows}
    (hs : Copies H l) : Records H.toFinset (Cable.mirror l) := by
  intro u v
  have rev : (u.val,v.val) ∈ l.map Prod.swap ↔ (v.val,u.val) ∈ l := by
    rw [List.mem_map]
    refine ⟨?_,fun p => ⟨_,p,rfl⟩⟩
    rintro ⟨⟨a,b⟩,h,eq⟩
    obtain ⟨e,e'⟩ := Prod.mk.inj eq
    exact (show (v.val,u.val) = (a,b) from Prod.ext e'.symm e.symm) ▸ h
  rw [Cable.mirror,List.mem_append,rev,Crossing.occurrence hs,Multiset.mem_toFinset]

theorem Copies.treeRecords {n : ℕ} {T : Labels n} {l : Rows}
    (hs : Copies T.val l) : Records T (Cable.mirror l) := by
  simpa using hs.mirror

theorem Copies.prune {n : ℕ} {T : Labels n} {G H : Multiset (Label n)} {l t : Rows}
    (hs : Copies T.val t) (drop : Copies H l) (split : T.val = G + H) :
    Copies G (Cable.prune t l) := by
  have dis := Multiset.disjoint_of_nodup_add (show (G + H).Nodup by
    rw [←split];exact T.nodup)
  have test := hs.subtract drop.mirror
  have good : G.filter (fun e => e ∉ H.toFinset) = G :=
    Multiset.filter_eq_self.mpr fun _ h => fun eh =>
      Multiset.disjoint_left.mp dis h (Multiset.mem_toFinset.mp eh)
  have bad : H.filter (fun e => e ∉ H.toFinset) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ h => fun eh => eh (Multiset.mem_toFinset.mpr h)
  rw [split,Multiset.filter_add,good,bad,add_zero] at test
  exact test

namespace MarkerBuild

def base (tree : Rows) (past : List Past) (events : List Event) : Rows :=
  prune tree ((past.map (·.2.1) ++ past.map (·.2.2)) ++ events.map (·.2.1))

abbrev baseCode := encPair linksCode listsCode

section
attribute [local irreducible] encPair encNat encBits encUnary encList encRat keepBase

theorem mirror_poly : ComputableInPolyTime mirror linksCode linksCode := by
  have u := fst encNat encNat
  have v := snd encNat encNat
  have swap := ComputableInPolyTime.map (v.prod u)
  exact (listAppend indexCode).comp (id'.prod swap)

theorem base_poly :
    ComputableInPolyTime (fun p : Rows × List Past × List Event => base p.1 p.2.1 p.2.2)
      baseCode linksCode := by
  have t := fst linksCode listsCode
  have p := snd linksCode listsCode
  have old := snd encNat (encPair indexCode indexCode)
  have a := (ComputableInPolyTime.map old.fst').comp p.fst'
  have b := (ComputableInPolyTime.map old.snd').comp p.fst'
  have e := (ComputableInPolyTime.map
    (snd Pins.portCode (encPair indexCode encNat)).fst').comp p.snd'
  have ab := (listAppend indexCode).comp (a.prod b)
  have abe := (listAppend indexCode).comp (ab.prod e)
  exact keepBase_poly.comp (t.prod (mirror_poly.comp abe))
end
end MarkerBuild
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.Copies.prune
#print axioms Reservations.Paper.Cable.MarkerBuild.base_poly
