import PaperAdmissible
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Executing §8's tests for a specified split

For each flexible direction, the input records the opposite original
cell together with the current rational mass. The test reports rule (i),
the decision of rule (iii), and all witnesses from the candidate list.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 2400000

abbrev Weight := Node × ℚ
abbrev Weights := List Weight
abbrev weightEnc := encPair natEncoding encRat
abbrev weightsEnc := encList weightEnc
abbrev splitEnc := encPair probeEnc (encPair natEncoding weightsEnc)
abbrev SplitInput := Probe × Node × Weights
abbrev replyEnc := encPair encBool (encPair encBool toursEncoding)

def portion (n : ℕ) (B : Node) (j : Weight) := if within n j.1 B then j.2 else 0

def amount (n : ℕ) (F : Weights) (B : Node) :=
  (F.map (portion n B)).sum

def short (p : Raw) (D : Node) (F : Weights) (I : Node) :=
  let n := Prim.cities (normalize p.1)
  decide (amount n F I < 1 - across p D I) ||
    decide (amount n F (other n D I) < ((border p D - 2) - (border p I - 2))/2)

def witness (p : SplitInput) (I : Node) :=
  admissible p.1 p.2.1 I &&
    short (p.1.1.1.1.1,p.1.1.1.2) p.2.1 p.2.2 I

def splitReply (q : SplitInput × Nodes) :=
  let p := q.1
  let e := border (p.1.1.1.1.1,p.1.1.1.2) p.2.1 - 2
  let total := (p.2.2.map Prod.snd).sum
  let W := q.2.filter (witness p)
  (decide (1 + e < total),decide (e ≤ total) && W.isEmpty,W)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair within other border across admissible

abbrev cityEnc := encPair encUnary natEncoding

theorem portion_poly :
    ComputableInPolyTime (fun p : (ℕ × Node) × Weight => portion p.1.1 p.1.2 p.2)
      (encPair cityEnc weightEnc) encRat := by
  have hp := fst cityEnc weightEnc
  have hj := snd cityEnc weightEnc
  have ht := within_poly.comp (hp.fst'.prod (hj.fst'.prod hp.snd'))
  exact ComputableInPolyTime.ite ht hj.snd' (const 0)

theorem amount_poly :
    ComputableInPolyTime (fun q : (ℕ × Node) × Weights => amount q.1.1 q.2 q.1.2)
      (encPair cityEnc weightsEnc) encRat := by
  exact sum_poly.comp (mapWith portion_poly (fst cityEnc weightsEnc) (snd cityEnc weightsEnc))

attribute [local irreducible] amount

theorem short_poly :
    ComputableInPolyTime (fun q : (Raw × Node × Weights) × Node => short q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair suppliedEncoding (encPair natEncoding weightsEnc)) natEncoding)
      encBool := by
  let e := encPair suppliedEncoding (encPair natEncoding weightsEnc)
  have hp := fst e natEncoding
  have hi := snd e natEncoding
  have hd := hp.snd'.fst'
  have hf := hp.snd'.snd'
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst'.fst')
  have hy := other_poly.comp (hn.prod (hd.prod hi))
  have ha := amount_poly.comp ((hn.prod hi).prod hf)
  have hb := amount_poly.comp ((hn.prod hy).prod hf)
  have hc := rat_sub' (const 1) (across_poly.comp (hp.fst'.prod (hd.prod hi)))
  have he := rat_sub' (border_poly.comp (hp.fst'.prod hd)) (const 2)
  have hg := rat_sub' (border_poly.comp (hp.fst'.prod hi)) (const 2)
  exact bool_or' (rat_lt' ha hc) (rat_lt' hb (rat_div' (rat_sub' he hg) (const 2)))

attribute [local irreducible] short

theorem witness_poly :
    ComputableInPolyTime (fun q : SplitInput × Node => witness q.1 q.2)
      (encPair splitEnc natEncoding) encBool := by
  have hp := fst splitEnc natEncoding
  have hi := snd splitEnc natEncoding
  have hq := hp.fst'.fst'.fst'
  have hr := hq.fst'.fst'.prod hq.snd'
  have ha := admissible_poly.comp (hp.fst'.prod (hp.snd'.fst'.prod hi))
  exact bool_and' ha (short_poly.comp ((hr.prod hp.snd').prod hi))

attribute [local irreducible] witness

theorem splitReply_poly :
    ComputableInPolyTime splitReply (encPair splitEnc toursEncoding) replyEnc := by
  have hp := fst splitEnc toursEncoding
  have hq := hp.fst'.fst'.fst'
  have hr := hq.fst'.fst'.prod hq.snd'
  have he := rat_sub' (border_poly.comp (hr.prod hp.snd'.fst')) (const 2)
  have hw := filterWith witness_poly hp (snd splitEnc toursEncoding)
  have ht := sum_poly.comp ((ComputableInPolyTime.map (snd natEncoding encRat)).comp hp.snd'.snd')
  have ha := rat_lt' (rat_add' (const 1) he) ht
  have hb := bool_and' (rat_le' he ht) ((listIsEmpty' natEncoding).comp hw)
  exact ha.prod (hb.prod hw)
end

theorem split_machine : Machine (encPair splitEnc toursEncoding) replyEnc splitReply :=
  compile splitReply_poly

open Finset TSPGap Laminar
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}

noncomputable def flexibleMass (n : ℕ) (F : Weights) (B : Finset (Fin n)) :=
  (F.map (fun j => if decode n j.1 ⊆ B then (j.2:ℝ) else 0)).sum

theorem amount_eq (n : ℕ) (F : Weights) (B : Node) :
    (amount n F B : ℝ) = flexibleMass n F (decode n B) := by
  rw [amount,cast_sum,List.map_map,flexibleMass]
  exact congrArg List.sum (List.map_congr_left fun j _ => by
    simp [portion,within_iff]; split <;> simp)

theorem short_iff (hn : 0 < n) (c : Prices n) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (D : Node) (F : Weights) (I : Node) :
    short (input c,xs) D F I = true ↔
      HeadTripod.Witness.shortfall (x := edgeVec n xs) (decode n D) (flexibleMass n F) (decode n I) := by
  simp only [short,normalize_input,Prim.cities_correct,Bool.or_eq_true,decide_eq_true_eq]
  rw [← Rat.cast_lt (K := ℝ),← Rat.cast_lt (K := ℝ) (p := amount n F (other n D I))]
  simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat,Rat.cast_div,amount_eq,decode_other,
    across_eq c hl hx,border_eq hn c hl hx,HeadTripod.Witness.shortfall,Admissible.missing]

theorem witness_iff (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) (K : Nodes)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D I : Node) (hd : (decode n D).Nonempty)
    (F : Weights) :
    witness (((((input c,s),xs),r.val),K),D,F) I = true ↔
      HeadTripod.Witness.admissible (d := d) hn r (· ∈ readFamily n K) (decode n D) (decode n I) ∧
      HeadTripod.Witness.shortfall (x := edgeVec n xs) (decode n D) (flexibleMass n F) (decode n I) := by
  rw [witness,Bool.and_eq_true,admissible_iff hn hc hl hx hs r K hk D I hd,short_iff hn c hl hx]

end Reservations.Paper
#print axioms Reservations.Paper.split_machine
