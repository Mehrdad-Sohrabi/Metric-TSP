import CloudJointMateSeed
import CloudJointDistrictTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Rational edge costs from binary endpoints

Neither endpoint of a malformed machine query is expanded into
unary. The table index is bounded by the listed pairs instead. -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 9700

abbrev seedCode := encPair OldRows.firstCode paidCode
abbrev seedEdgeCode := encPair seedCode indexCode
abbrev bedCode := encPair seedCode encRat
abbrev bedEdgeCode := encPair bedCode indexCode

private def locate {α : Type} [DecidableEq α] (L : List α) (x : α) := L.idxOf x

private theorem locate_eq (L : Rows) (x : Index) : locate L x = L.idxOf x := by
  unfold locate
  induction L with
  | nil => rfl
  | cons h t ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

section
attribute [local irreducible] encBits encRat encNat encUnary encList encPair encBool edgePairs

theorem binary_pairs : ComputableInPolyTime edgePairs encUnary linksCode := by
  have conv : ComputableInPolyTime (id : Index → Index) positionCode indexCode :=
    (unary_to_binary.comp (fst encUnary encUnary)).prod (unary_to_binary.comp (snd encUnary encUnary))
  have time := (ComputableInPolyTime.map conv).comp SmallCut.pairs_poly
  simp only [Function.comp_def,List.map_id_fun,id_eq] at time
  exact time

theorem minmax_poly : ComputableInPolyTime (fun e : Index =>
    (min e.1 e.2,max e.1 e.2)) indexCode indexCode := by
  have i := fst encNat encNat
  have j := snd encNat encNat
  refine (ite_decide (binary_lt' j i) (j.prod i) (i.prod j)).of_enc_eq fun p => ?_
  apply congrArg indexCode
  rcases le_or_gt p.1 p.2 with h|h
  · simp [h.not_gt,min_eq_left h,max_eq_right h]
  simp [h,min_eq_right h.le,max_eq_left h.le]

theorem priceLookup_poly {α : Type} {src : α ↪ List Bool} {n : α → ℕ}
    {xs : α → List ℚ} {e : α → Index}
    (hn : ComputableInPolyTime n src encUnary)
    (hx : ComputableInPolyTime xs src (encList encRat))
    (he : ComputableInPolyTime e src indexCode) :
    ComputableInPolyTime (fun p => edgeEntry (n p) (xs p) (e p).1 (e p).2) src encRat := by
  have pos : ComputableInPolyTime
      (fun p => (edgePairs (n p)).idxOf
        (min (e p).1 (e p).2,max (e p).1 (e p).2)) src encUnary :=
    (idxOfWithInput (binary_pairs.comp hn) (minmax_poly.comp he)).of_enc_eq fun p =>
      congrArg encUnary (locate_eq _ _).symm
  exact ite_decide (decide_eq' he.fst' he.snd') (const 0) (listGetDWithInput hx pos 0)

theorem remains_poly :
    ComputableInPolyTime (fun x : Job × ℕ => remains x.1 x.2)
      (encPair paidCode encNat) encBool := by
  have v := (fst paidCode encNat).snd'
  have i := snd paidCode encNat
  exact bool_and' (contains v.fst' i) (bool_not.comp (contains v.snd' i))

theorem localEdge_poly :
    ComputableInPolyTime (fun x : Job × Index => localEdge x.1 x.2)
      (encPair paidCode indexCode) encBool := by
  have v := fst paidCode indexCode
  have e := snd paidCode indexCode
  exact bool_and' (bool_not.comp (decide_eq' e.fst' e.snd'))
    (bool_and' (remains_poly.comp (v.prod e.fst')) (remains_poly.comp (v.prod e.snd')))

theorem unitCost_poly :
    ComputableInPolyTime (fun x : Seed × Index => unitCost x.1 x.2)
      seedEdgeCode encRat := by
  have v := (fst seedCode indexCode).fst'.fst'
  exact priceLookup_poly v.fst' v.snd'.fst' (snd seedCode indexCode)

attribute [local irreducible] localEdge unitCost

theorem admissible_poly :
    ComputableInPolyTime (fun x : (Seed × ℚ) × Index => admissible x.1.1 x.1.2 x.2)
      bedEdgeCode encBool := by
  have v := fst bedCode indexCode
  have e := snd bedCode indexCode
  exact bool_and' (localEdge_poly.comp (v.fst'.snd'.prod e))
    (rat_lt' (unitCost_poly.comp (v.fst'.prod e)) v.snd')

attribute [local irreducible] admissible mirror

theorem priority_poly :
    ComputableInPolyTime (fun x : Seed × Index => priority x.1 x.2)
      seedEdgeCode encRat := by
  have v := fst seedCode indexCode
  have e := snd seedCode indexCode
  have used := contains (MarkerBuild.mirror_poly.comp v.fst'.snd') e
  have valid := admissible_poly.comp ((v.prod v.snd'.fst').prod e)
  exact ite' (bool_and' used valid) (const (-1)) unitCost_poly

attribute [local irreducible] priority tie

theorem comesFirst_poly :
    ComputableInPolyTime (fun x : (Seed × Index) × Index =>
      comesFirst x.1.1 x.1.2 x.2) (encPair seedEdgeCode indexCode) encBool := by
  have g := fst seedEdgeCode indexCode
  have f := snd seedEdgeCode indexCode
  have a := priority_poly.comp (g.fst'.prod f)
  have b := priority_poly.comp g
  exact bool_or' (rat_lt' a b) (bool_and' (decide_eq' a b)
    (binary_lt' (tie_poly.comp f) (tie_poly.comp g.snd')))

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.comesFirst_poly
