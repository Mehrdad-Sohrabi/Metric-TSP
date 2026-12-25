import PaperGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A polynomial-time local wall step, including all three tests

The input includes the candidate inner sets, current retention list,
remaining children, live flexible rows for each split, and weights on
the selected pole-path split. The output keeps all successful split
indices, the separate options for each admissible inner set, and the
witnesses for the pole test. These are local inputs and outputs at a
positive-price cell, before any loss there.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 1400000

abbrev MassRow := Prim.Pair × Weights
abbrev massRowEnc := encPair Price.pairEnc weightsEnc
abbrev massRowsEnc := encList massRowEnc
abbrev testsEnc := encPair massRowsEnc (encPair piecesEnc weightsEnc)
abbrev situationEnc := encPair (encPair probeEnc natEncoding) (encPair toursEncoding toursEncoding)
abbrev stageArgsEnc := encPair encBool (encPair encRat encRat)
abbrev WallStep := ((Probe × Node) × Nodes × Nodes) ×
    (List MassRow × List PieceRow × Weights) × Bool × ℚ × ℚ
abbrev stepEnc := encPair situationEnc (encPair testsEnc stageArgsEnc)
abbrev resultWallEnc := encPair (encPair toursEncoding encNat)
  (encPair massRowsEnc (encPair repliesEnc toursEncoding))

def aboveCut (p : Raw × Node) (w : MassRow) :=
  decide (1 + (border p.1 p.2 - 2) < (w.2.map Prod.snd).sum)

def passed (q : WallStep) :=
  let m := q.1.1.1.1.1
  let D := q.1.1.2
  q.2.1.1.filter (aboveCut ((m.1.1,m.2),D))

def middle (q : WallStep) :=
  second ((q.1.1,q.2.1.2.1),q.1.2.2)

def lastTest (q : WallStep) :=
  splitReply ((q.1.1.1,q.1.1.2,q.2.1.2.2),q.1.2.2)

def outcomes (q : WallStep) : Flags :=
  (!(passed q).isEmpty,(middle q).1,(lastTest q).2.1)

def dispatchData (q : WallStep) : WallInput :=
  let m := q.1.1.1.1.1
  ((((m.1.1,m.2),q.1.1.2),q.1.2.1),(q.1.1.1.1.2,q.2.2),outcomes q)

def wallStep (q : WallStep) :=
  (dispatch (dispatchData q),passed q,(middle q).2,(lastTest q).2.2)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair border splitReply second dispatch

theorem aboveCut_poly :
    ComputableInPolyTime (fun p : (Raw × Node) × MassRow => aboveCut p.1 p.2)
      (encPair rawDEnc massRowEnc) encBool := by
  have hp := fst rawDEnc massRowEnc
  have hw := (snd rawDEnc massRowEnc).snd'
  have he := rat_sub' (border_poly.comp hp) (const 2)
  have ht := sum_poly.comp ((ComputableInPolyTime.map (snd natEncoding encRat)).comp hw)
  exact rat_lt' (rat_add' (const 1) he) ht

attribute [local irreducible] aboveCut

theorem passed_poly : ComputableInPolyTime passed stepEnc massRowsEnc := by
  have h : ComputableInPolyTime (fun q : WallStep => q) stepEnc stepEnc := id'
  have hm := h.fst'.fst'.fst'.fst'.fst'
  have hp := (hm.fst'.fst'.prod hm.snd').prod h.fst'.fst'.snd'
  exact filterWith aboveCut_poly hp h.snd'.fst'.fst'

theorem middle_poly :
    ComputableInPolyTime middle stepEnc (encPair encBool repliesEnc) := by
  have h : ComputableInPolyTime (fun q : WallStep => q) stepEnc stepEnc := id'
  have hp := h.fst'.fst'.prod h.snd'.fst'.snd'.fst'
  exact second_poly.comp (hp.prod h.fst'.snd'.snd')

theorem lastTest_poly : ComputableInPolyTime lastTest stepEnc replyEnc := by
  have h : ComputableInPolyTime (fun q : WallStep => q) stepEnc stepEnc := id'
  have hp := h.fst'.fst'
  have hq := hp.fst'.prod (hp.snd'.prod h.snd'.fst'.snd'.snd')
  exact splitReply_poly.comp (hq.prod h.fst'.snd'.snd')

attribute [local irreducible] passed middle lastTest

theorem outcomes_poly : ComputableInPolyTime outcomes stepEnc flagsEnc := by
  have h1 := bool_not.comp ((listIsEmpty' massRowEnc).comp passed_poly)
  exact h1.prod (middle_poly.fst'.prod lastTest_poly.snd'.fst')

attribute [local irreducible] outcomes

theorem dispatchData_poly : ComputableInPolyTime dispatchData stepEnc wallEnc := by
  have h : ComputableInPolyTime (fun q : WallStep => q) stepEnc stepEnc := id'
  have hp := h.fst'.fst'
  have hr := hp.fst'.fst'
  have hm := hr.fst'
  have hc := ((hm.fst'.fst'.prod hm.snd').prod hp.snd').prod h.fst'.snd'.fst'
  exact hc.prod ((hr.snd'.prod h.snd'.snd').prod outcomes_poly)

attribute [local irreducible] dispatchData

theorem wallStep_poly : ComputableInPolyTime wallStep stepEnc resultWallEnc :=
  (dispatch_poly.comp dispatchData_poly).prod
    (passed_poly.prod (middle_poly.snd'.prod lastTest_poly.snd'.snd'))
end

theorem wall_machine : Machine stepEnc resultWallEnc wallStep := compile wallStep_poly

open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}
  (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
  (C : ChildTrees d) (L : d.Schedules (Near.feasible_gap hx))
  {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
  (r : Fin n) (K : Nodes) {A : Finset (Fin n)}

local notation "𝕗" => portionAt (T := T) C L (metric_gap hc) hK
local notation "ℙ" => (fun U => U ∈ readFamily n K)
local notation "𝕁" => MeetsSide (T := T) hn hc hx C L hK r K

def WeightTable (A : Finset (Fin n)) (M : List MassRow) :=
  let rep := fun (S : WallSplit C A) (w : MassRow) =>
    w.1 = (S.a.val,S.a'.val) ∧ DescribesSplit (T := T) hn hc hx C L hK r K S.R S.a S.a' w.2
  (∀ w ∈ M, ∃ S : WallSplit C A, rep S w) ∧ (∀ S : WallSplit C A, ∃ w ∈ M, rep S w)

def passesFirst (A : Finset (Fin n)) :=
  ∃ S : WallSplit C A,
    1 + (cutSum (edgeVec n xs) A - 2) < flexTotal hn C 𝕗 r ℙ A S.R S.a S.a'

theorem aboveCut_iff (hl : xs.length = (edgePairs n).length) (D : Node)
    (S : WallSplit C (decode n D)) (w : MassRow)
    (hw : DescribesSplit (T := T) hn hc hx C L hK r K S.R S.a S.a' w.2) :
    aboveCut ((input c,xs),D) w = true ↔
    1 + (cutSum (edgeVec n xs) (decode n D) - 2) <
      flexTotal hn C 𝕗 r ℙ (decode n D) S.R S.a S.a' := by
  have ht : ((w.2.map Prod.snd).sum : ℝ) = flexTotal hn C 𝕗 r ℙ S.R.P S.R S.a S.a' := by
    rw [cast_sum,List.map_map]
    exact hw (fun _ v => v)
  rw [S.hR] at ht
  rw [aboveCut,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),Rat.cast_add,Rat.cast_one,
    Rat.cast_sub,Rat.cast_ofNat,border_eq hn c hl hx,ht]

theorem first_iff (hl : xs.length = (edgePairs n).length)
    (D : Node) (M : List MassRow)
    (hm : WeightTable (T := T) hn hc hx C L hK r K (decode n D) M) :
    existsHit M (aboveCut ((input c,xs),D)) = true ↔
      passesFirst (T := T) hn hc hx C L hK r K (decode n D) := by
  rw [existsHit_iff]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨S,_,hS⟩ := hm.1 w hw
    exact ⟨S,(aboveCut_iff (T := T) hn hc hx C L hK r K hl D S w hS).mp h⟩
  · rintro ⟨S,h⟩
    obtain ⟨w,hw,_,hS⟩ := hm.2 S
    exact ⟨w,hw,(aboveCut_iff (T := T) hn hc hx C L hK r K hl D S w hS).mpr h⟩

def request (c : Prices n) (xs : List ℚ) (s : ℚ) (r : Fin n) (K : Nodes)
    (D : Node) (V Q : Nodes) (M : List MassRow) (P : List PieceRow) (F : Weights)
    (rem : Bool) (incoming z : ℚ) : WallStep :=
  let p : Probe := ((((input c,s),xs),r.val),K)
  (((p,D),V,Q),(M,P,F),rem,incoming,z)

theorem outcomes_spec (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (V Q : Nodes)
    (hq : CoversSides (edgeVec n xs) (decode n D) r Q)
    (M : List MassRow) (hm : WeightTable (T := T) hn hc hx C L hK r K (decode n D) M)
    (P : List PieceRow) (hp : FullTable (T := T) hn hc hx C L hK r K (decode n D) P)
    (S : WallSplit C (decode n D)) (F : Weights)
    (hf : DescribesSplit (T := T) hn hc hx C L hK r K S.R S.a S.a' F)
    (rem : Bool) (incoming z : ℚ) :
    let q := request c xs s r K D V Q M P F rem incoming z
    ((outcomes q).1 = true ↔ passesFirst (T := T) hn hc hx C L hK r K (decode n D)) ∧
    ((outcomes q).2.1 = true ↔
      ∀ I, Witness.admissible (d := d) hn r ℙ (decode n D) I →
        ∃ B : WallSplit C (decode n D), ∃ i j, i ≠ j ∧ 𝕁 B I i ∧ 𝕁 B (decode n D ∪ I)ᶜ j) ∧
    ((outcomes q).2.2 = true ↔
      Witness.stop (T := T) hn C L (metric_gap hc) hK r ℙ S.R S.a S.a') := by
  have hne : (decode n D).Nonempty := S.hR ▸ S.R.upper.nonempty
  have hq' : CoversSides (edgeVec n xs) S.R.P r Q := S.hR.symm ▸ hq
  exact ⟨first_iff (T := T) hn hc hx C L hK r K hl D M hm,
    second_spec (T := T) hn hc hx C L hK r K hl hs hk D hne P hp Q hq,
    (split_spec (T := T) hn hc hx C L hK r K S.R S.a S.a' hl hs hk D S.hR.symm F hf Q hq').2⟩

/-- The final decision for a positive-price cell with a specified split.
For rule (iii), the caller designates the split on the pole path.
The other two tests use the entire table of splits. -/
theorem wall_spec (hl : xs.length = (edgePairs n).length) (hs : (s:ℝ) = d.u)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (V Q : Nodes)
    (hq : CoversSides (edgeVec n xs) (decode n D) r Q)
    (M : List MassRow) (hm : WeightTable (T := T) hn hc hx C L hK r K (decode n D) M)
    (P : List PieceRow) (hp : FullTable (T := T) hn hc hx C L hK r K (decode n D) P)
    (S : WallSplit C (decode n D)) (F : Weights)
    (hf : DescribesSplit (T := T) hn hc hx C L hK r K S.R S.a S.a' F)
    (hv : family n V = (HeadTripod.remaining L S.R).image S.R.kid)
    (hu : (V.map (decode n)).Nodup)
    (rem : Bool) (incoming z : ℚ) :
    let q := request c xs s r K D V Q M P F rem incoming z
    let big := (observed (T := T) hn C L (metric_gap hc) hK r ℙ S.R).matrix.large
    let e := cutSum (edgeVec n xs) (decode n D) - 2
    let a := enabled (r ∉ decode n D) e big.card rem incoming z
    let one := a.1 ∧ passesFirst (T := T) hn hc hx C L hK r K (decode n D)
    let two := a.2.1 ∧
      ∀ I, Witness.admissible (d := d) hn r ℙ (decode n D) I →
        ∃ B : WallSplit C (decode n D), ∃ i j, i ≠ j ∧ 𝕁 B I i ∧ 𝕁 B (decode n D ∪ I)ᶜ j
    let three := a.2.2 ∧ Witness.stop (T := T) hn C L (metric_gap hc) hK r ℙ S.R S.a S.a'
    let result := (wallStep q).1
    family n result.1 = big.image S.R.kid ∧
    (result.2 = 1 ↔ one) ∧
    (result.2 = 2 ↔ ¬one ∧ two) ∧
    (result.2 = 3 ↔ ¬one ∧ ¬two ∧ three) ∧
    (result.2 = 0 ↔ ¬one ∧ ¬two ∧ ¬three) := by
  have hbig := poles_spec (T := T) hn hc hx C L hK r K S.R hl D S.hR.symm V hv hu
  have ho := outcomes_spec (T := T) hn hc hx C L hK r K hl hs hk D V Q hq M hm P hp S F hf
    rem incoming z
  have h := dispatch_spec hn c hl hx D V r rem incoming z
    (outcomes (request c xs s r K D V Q M P F rem incoming z))
  dsimp only at hbig ho h
  simp only [truth,ho.1,ho.2.1,ho.2.2,hbig.2] at h
  exact ⟨hbig.1,h.2⟩

end Reservations.Paper
#print axioms Reservations.Paper.wall_machine
#print axioms Reservations.Paper.outcomes_spec
#print axioms Reservations.Paper.wall_spec
