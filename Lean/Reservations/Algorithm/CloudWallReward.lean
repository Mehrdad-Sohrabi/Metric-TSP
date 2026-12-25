import CloudWallDecode
import CloudWallProgramTime
import CloudFlexTotals
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact rewards of both possible orientations on the selected list. -/
namespace Reservations.Paper.Proposals
open TSPGap Flex SmallCut MetricTSP Exterior.Proposals
set_option maxHeartbeats 1750000
set_option maxRecDepth 6600

def minus (n : ℕ) (P : Cell) := (List.range n).filter fun i => !P.contains i
def common (P Q : Cell) := P.filter (fun i => Q.contains i)

def column (n : ℕ) (xs : List ℚ) (V : Cell) (i j : ℕ) :=
  if V.contains j then edgeEntry n xs i j else 0

def stream (n : ℕ) (xs : List ℚ) (U V : Cell) (i : ℕ) :=
  if U.contains i then ((List.range n).map (column n xs V i)).sum else 0

def crossing (n : ℕ) (xs : List ℚ) (U V : Cell) :=
  ((List.range n).map (stream n xs U V)).sum

def prize (n : ℕ) (xs : List ℚ) (a : Scored) (U : Cell) :=
  a.1 * max 0 (1 - (crossing n xs U (minus n a.2.1) -
    crossing n xs U (common a.2.2.1 a.2.2.2.1)))

def prizes (n : ℕ) (xs : List ℚ) (a : Scored) : ℚ × ℚ :=
  (prize n xs a a.2.2.2.2.1,prize n xs a a.2.2.2.2.2)

section Proof
open Finset

theorem minus_eq (n : ℕ) (P : Cell) : members n (minus n P) = (members n P)ᶜ := by
  ext i
  simp [mem_members,minus,i.isLt]

theorem common_eq (n : ℕ) (P Q : Cell) :
    members n (common P Q) = members n P ∩ members n Q := by
  ext i
  simp [mem_members,common]

theorem range_cast (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum:ℝ) = ∑ i : Fin n, (f i.val:ℝ) := by
  have e : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [e,Rat.cast_list_sum]
  conv_rhs => rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  rw [List.map_map,List.map_map]
  rfl

theorem crossing_eq (n : ℕ) (xs : List ℚ) (U V : Cell) :
    (crossing n xs U V:ℝ) = pairSum (edgeVec n xs) (members n U) (members n V) := by
  simp only [crossing,range_cast,pairSum,members,sum_filter,stream,column,List.contains_iff_mem,
    apply_ite Rat.cast, Rat.cast_zero,edgeVec_mk]

theorem prize_eq (n : ℕ) (xs : List ℚ) (a : Scored) (U : Cell) :
    (prize n xs a U:ℝ) = (a.1:ℝ) * reward (edgeVec n xs) (members n a.2.1) (members n U)
      (members n a.2.2.1) (members n a.2.2.2.1) := by
  simp only [prize,reward,Rat.cast_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one,
    crossing_eq,minus_eq,common_eq]

theorem prizes_eq (n : ℕ) (xs : List ℚ) (a : Scored) :
    let z := unpack n a
    (((prizes n xs a).1:ℝ),((prizes n xs a).2:ℝ)) =
      (z.1 * reward (edgeVec n xs) z.2.1 z.2.2.2.2.1 z.2.2.1 z.2.2.2.1,
       z.1 * reward (edgeVec n xs) z.2.1 z.2.2.2.2.2 z.2.2.1 z.2.2.2.1) :=
  Prod.ext (prize_eq _ _ _ _) (prize_eq _ _ _ _)

end Proof

section Time
open Turing Turing.MultiTapeTM ComputableInPolyTime
abbrev graphCode := encPair encUnary (encList encRat)
abbrev flowCode := encPair graphCode sidesCode
abbrev prizeCode := encPair graphCode scoredCode

attribute [local irreducible] encNat encRat encUnary encList encPair

theorem minus_poly :
    ComputableInPolyTime (fun p : ℕ × Cell => minus p.1 p.2) inclusionCode nodeCode :=
  filterWith (bool_not.comp (contains (fst nodeCode encNat) (snd nodeCode encNat)))
    (snd encUnary nodeCode) (binary_range.comp (fst encUnary nodeCode))

theorem common_poly : ComputableInPolyTime (fun p : Cell × Cell => common p.1 p.2)
    sidesCode nodeCode :=
  filterWith (contains (fst nodeCode encNat) (snd nodeCode encNat))
    (snd nodeCode nodeCode) (fst nodeCode nodeCode)

theorem column_poly :
    ComputableInPolyTime (fun p : (((ℕ × List ℚ) × Cell) × ℕ) × ℕ =>
      column p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair graphCode nodeCode) encUnary) encUnary) encRat := by
  let e := encPair (encPair graphCode nodeCode) encUnary
  have q := fst e encUnary
  have j := snd e encUnary
  have hit := contains q.fst'.snd' (unary_to_binary.comp j)
  exact ComputableInPolyTime.ite hit
    (edge_poly q.fst'.fst'.fst' q.fst'.fst'.snd' q.snd' j) (const 0)

attribute [local irreducible] column

theorem stream_poly :
    ComputableInPolyTime (fun p : ((ℕ × List ℚ) × Cell × Cell) × ℕ =>
      stream p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair flowCode encUnary) encRat := by
  have p := fst flowCode encUnary
  have i := snd flowCode encUnary
  have hit := contains p.snd'.fst' (unary_to_binary.comp i)
  have L := mapWith column_poly ((p.fst'.prod p.snd'.snd').prod i) (range.comp p.fst'.fst')
  exact ComputableInPolyTime.ite hit (rationalSum_poly.comp L) (const 0)

attribute [local irreducible] stream

theorem crossing_poly :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × Cell × Cell =>
      crossing p.1.1 p.1.2 p.2.1 p.2.2) flowCode encRat :=
  rationalSum_poly.comp (mapWith stream_poly id' (range.comp (fst graphCode sidesCode).fst'))

attribute [local irreducible] crossing minus common

theorem prize_poly :
    ComputableInPolyTime (fun p : ((ℕ × List ℚ) × Scored) × Cell =>
      prize p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair prizeCode nodeCode) encRat := by
  have p := fst prizeCode nodeCode
  have a := p.snd'
  have u := snd prizeCode nodeCode
  have out := minus_poly.comp (p.fst'.fst'.prod a.snd'.fst')
  have contact := common_poly.comp (a.snd'.snd'.fst'.prod a.snd'.snd'.snd'.fst')
  have b := crossing_poly.comp (p.fst'.prod (u.prod out))
  have c := crossing_poly.comp (p.fst'.prod (u.prod contact))
  have d := rat_sub' (const 1) (rat_sub' b c)
  exact rat_mul' a.fst' ((ite_decide (rat_le' (const 0) d) d (const 0)).of_enc_eq
    (fun _ => by simp only [max_def,Function.comp_apply]))

attribute [local irreducible] prize

theorem prizes_poly :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × Scored => prizes p.1.1 p.1.2 p.2)
      prizeCode (encPair encRat encRat) := by
  have a := (snd graphCode scoredCode).snd'.snd'.snd'.snd'
  exact (prize_poly.comp (id'.prod a.fst')).prod (prize_poly.comp (id'.prod a.snd'))

end Time
end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.prizes_eq
#print axioms Reservations.Paper.Proposals.prizes_poly
