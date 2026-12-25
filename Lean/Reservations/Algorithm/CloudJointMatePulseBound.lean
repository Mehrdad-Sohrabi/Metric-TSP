import CloudWallAction
import CloudJointMatePlayTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A step removes one occurrence and adds just one available label.
The bank also includes the two fallback labels used on malformed inputs. -/

namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
set_option maxRecDepth 11900

theorem chosen_mem (n : ℕ) (E : List Entry) (cur : Rows) (s : Stage) :
    linkOf (chosenPair n E cur s).2 ∈ bank s := by
  have first (xs : List OptionPair) : xs.getD 0 default = default ∨ xs.getD 0 default ∈ xs := by
    cases xs with
    | nil => exact .inl rfl
    | cons t l => exact .inr List.mem_cons_self
  have choice : chosenPair n E cur s = default ∨ chosenPair n E cur s ∈ options s :=
    (first ((options s).filter (allowed n E cur s))).imp_right (fun h => (List.mem_filter.mp h).1)
  rcases choice with h|h
  · rw [h]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h))

theorem pulse_size (n : ℕ) (E : List Entry) (ord : List PairRow) (cur : Rows) (s : Stage) :
    (encList indexCode (pulse n E ord cur s)).length ≤
      (encList indexCode cur).length + (encList indexCode (bank s)).length := by
  let t := chosenPair n E cur s
  have bound (e : Index) (he : e ∈ bank s) :
      (encList indexCode (e :: without (linkOf t.1) cur)).length ≤
        (encList indexCode cur).length + (encList indexCode (bank s)).length := by
    have one := length_encList_sublist indexCode (List.singleton_sublist.mpr he)
    have tail := without_size (linkOf t.1) cur
    simp only [encList_cons,List.length_append,encList_nil,List.length_nil] at one ⊢
    omega
  unfold pulse
  exact bound _ (by split;exact chosen_mem n E cur s;exact List.mem_cons_self)

section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary
  pinned linkOf

theorem options_poly : ComputableInPolyTime options Mate.Post.stageCode (encList duoCode) := by
  have q := (id' (encIn:=Mate.Post.stageCode)).fst'.snd'.snd'.fst'
  have each := mapWith (id' (encIn:=duoCode)) (snd tableCode entryCode) (fst tableCode entryCode)
  exact flatMapWith each q q

attribute [local irreducible] options

theorem bank_poly : ComputableInPolyTime bank Mate.Post.stageCode linksCode := by
  have first := linkOf_poly.comp (pinned_poly.comp (id' (encIn:=Mate.Post.stageCode)).fst'.snd')
  have xs := (ComputableInPolyTime.map (linkOf_poly.comp (snd entryCode entryCode))).comp options_poly
  have second := (cons indexCode).comp ((const (linkOf (default : OptionPair).2)).prod xs)
  exact (cons indexCode).comp (first.prod second)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.pulse_size
#print axioms Reservations.Paper.Due.bank_poly
