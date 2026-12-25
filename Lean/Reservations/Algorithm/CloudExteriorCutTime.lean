import CloudExteriorCut
import CloudExteriorEventTime
import CloudWallReward
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Paper.Flex Paper.SmallCut Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
attribute [local irreducible] encUnary encNat encRat encIntBin encPair encList encBool
variable {α : Type} {src : α ↪ List Bool} {P U : α → List ℕ} {e : α → Pair}

theorem inside_time (hp : ComputableInPolyTime P src (encList encNat))
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun x => inside (P x) (e x)) src encBool :=
  bool_and' (bool_and' (bool_not.comp (decide_eq' he.fst' he.snd'))
    (contains hp (unary_to_binary.comp he.fst'))) (contains hp (unary_to_binary.comp he.snd'))

theorem bridge_time (hp : ComputableInPolyTime P src (encList encNat))
    (hu : ComputableInPolyTime U src (encList encNat))
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun x => bridge (P x) (U x) (e x)) src encBool := by
  have i := unary_to_binary.comp he.fst'
  have j := unary_to_binary.comp he.snd'
  exact bool_or' (bool_and' (contains hp i) (contains hu j))
    (bool_and' (contains hp j) (contains hu i))

theorem inward_time (hp : ComputableInPolyTime P src (encList encNat))
    (hu : ComputableInPolyTime U src (encList encNat))
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun x => inward (P x) (U x) (e x)) src encBool :=
  bool_and' (inside_time hp he) (bool_not.comp (decide_eq'
    (contains hu (unary_to_binary.comp he.fst')) (contains hu (unary_to_binary.comp he.snd'))))

theorem outward_time (hp : ComputableInPolyTime P src (encList encNat))
    (hu : ComputableInPolyTime U src (encList encNat))
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun x => outward (P x) (U x) (e x)) src encBool := by
  have i := unary_to_binary.comp he.fst'
  have j := unary_to_binary.comp he.snd'
  exact bool_or' (bool_and' (contains hu i) (bool_not.comp (contains hp j)))
    (bool_and' (contains hu j) (bool_not.comp (contains hp i)))

theorem size_time {n : α → ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hp : ComputableInPolyTime P src (encList encNat)) :
    ComputableInPolyTime (fun x => size (n x) (P x)) src encUnary :=
  (length_list encNat).comp (filterWith
    (contains (fst (encList encNat) encNat) (snd (encList encNat) encNat))
    hp (binary_range.comp hn))

theorem Event.Runs.imposeCount {n k : α → ℕ} {a b : α → Pair} {A : α → Event}
    {test : α → Pair → Bool} (h : Runs src A)
    (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src pairEnc)
    (hb : ComputableInPolyTime b src pairEnc)
    (ht : ComputableInPolyTime (fun p : α × Pair => test p.1 p.2) (encPair src pairEnc) encBool)
    (hk : ComputableInPolyTime k src encUnary) :
    Runs src (fun x => (A x).imposeCount (n x) (a x) (b x) (test x) (k x)) := by
  have hm := unary_add' (bit_time (ht.comp (id'.prod ha))) (bit_time (ht.comp (id'.prod hb)))
  have ok := bool_not.comp (unary_lt' hk hm)
  refine (h.restrict hn ht (unary_sub' hk hm)).guarded (ok.of_enc_eq ?_)
  intro x
  simp [adjustment]
  exact Bool.eq_iff_iff.mpr (by simp; exact ⟨of_decide_eq_true,decide_eq_true⟩)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Event.Runs.imposeCount
