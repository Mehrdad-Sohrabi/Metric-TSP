import PaperDecision
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The varying split in rule (ii) of §8

For each proposed inner set the program filters the splits independently.
The two flexible directions must start at the original parent, so their
original head sides have to equal D. The output preserves the split
indices available for the corresponding auxiliary arc.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 2400000

abbrev PieceRow := Prim.Pair × List (Node × Node)
abbrev pieceEnc := encPair Price.pairEnc (encList pairEnc)
abbrev piecesEnc := encList pieceEnc
abbrev MenuInput := (Probe × Node) × List PieceRow
abbrev menuEnc := encPair (encPair probeEnc natEncoding) piecesEnc
abbrev optionsEnc := encPair natEncoding piecesEnc
abbrev repliesEnc := encList optionsEnc
abbrev context2Enc := encPair cityEnc piecesEnc

def fromParent (n : ℕ) (D B : Node) (j : Node × Node) :=
  within n j.1 D && (within n D j.1 && within n j.2 B)

def commonEdge (n : ℕ) (D I : Node) (t : PieceRow) :=
  existsHit t.2 (fromParent n D I) && existsHit t.2 (fromParent n D (other n D I))

def options (n : ℕ) (D : Node) (P : List PieceRow) (I : Node) :=
  (I,P.filter (commonEdge n D I))

def filterInners (p : Probe × Node) (Q : Nodes) :=
  Q.filter (admissible p.1 p.2)

def replies (q : MenuInput × Nodes) :=
  let p := q.1
  let n := Prim.cities (normalize p.1.1.1.1.1.1)
  (filterInners p.1 q.2).map (options n p.1.2 p.2)

def second (q : MenuInput × Nodes) :=
  let ans := replies q
  (!(existsHit ans (fun t => t.2.isEmpty)),ans)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair within other admissible

theorem fromParent_poly :
    ComputableInPolyTime (fun p : (ℕ × Node × Node) × Node × Node =>
      fromParent p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair npEnc pairEnc) encBool := by
  have hp := fst npEnc pairEnc
  have hj := snd npEnc pairEnc
  have hn := hp.fst'
  have hd := hp.snd'.fst'
  have ha := within_poly.comp (hn.prod (hj.fst'.prod hd))
  have hb := within_poly.comp (hn.prod (hd.prod hj.fst'))
  have hc := within_poly.comp (hn.prod (hj.snd'.prod hp.snd'.snd'))
  exact bool_and' ha (bool_and' hb hc)

attribute [local irreducible] fromParent

theorem commonEdge_poly :
    ComputableInPolyTime (fun p : (ℕ × Node × Node) × PieceRow =>
      commonEdge p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair npEnc pieceEnc) encBool := by
  have hp := fst npEnc pieceEnc
  have ht := (snd npEnc pieceEnc).snd'
  have hy := hp.fst'.prod (hp.snd'.fst'.prod (other_poly.comp hp))
  exact bool_and' (hit_poly fromParent_poly hp ht) (hit_poly fromParent_poly hy ht)

attribute [local irreducible] commonEdge

theorem options_poly :
    ComputableInPolyTime (fun p : ((ℕ × Node) × List PieceRow) × Node =>
      options p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair context2Enc natEncoding) optionsEnc := by
  have hp := fst context2Enc natEncoding
  have hi := snd context2Enc natEncoding
  have hq := hp.fst'.fst'.prod (hp.fst'.snd'.prod hi)
  exact hi.prod (filterWith commonEdge_poly hq hp.snd')

theorem filterInners_poly :
    ComputableInPolyTime (fun q : (Probe × Node) × Nodes => filterInners q.1 q.2)
      (encPair (encPair probeEnc natEncoding) toursEncoding) toursEncoding := by
  let e := encPair probeEnc natEncoding
  have hp := fst e natEncoding
  have hi := snd e natEncoding
  have ht := admissible_poly.comp (hp.fst'.prod (hp.snd'.prod hi))
  exact filterWith ht (fst e toursEncoding) (snd e toursEncoding)

attribute [local irreducible] options filterInners

theorem replies_poly :
    ComputableInPolyTime replies (encPair menuEnc toursEncoding) repliesEnc := by
  have hp := fst menuEnc toursEncoding
  have hm := hp.fst'.fst'.fst'.fst'.fst'.fst'
  have hn := Prim.cities_poly.comp (normalize_poly.comp hm)
  have hq := (hn.prod hp.fst'.snd').prod hp.snd'
  have hi := filterInners_poly.comp (hp.fst'.prod (snd menuEnc toursEncoding))
  exact mapWith options_poly hq hi

attribute [local irreducible] replies

theorem second_poly :
    ComputableInPolyTime second (encPair menuEnc toursEncoding) (encPair encBool repliesEnc) := by
  have he := (listIsEmpty' pieceEnc).comp (snd natEncoding piecesEnc)
  have hb := (listIsEmpty' optionsEnc).comp ((ComputableInPolyTime.filter he).comp replies_poly)
  exact (bool_not.comp (bool_not.comp hb)).prod replies_poly
end

theorem second_machine : Machine (encPair menuEnc toursEncoding) (encPair encBool repliesEnc) second :=
  compile second_poly

open Finset TSPGap Laminar Laminar.HeadTripod
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}

theorem fromParent_iff (n : ℕ) (D B : Node) (j : Node × Node) :
    fromParent n D B j = true ↔ decode n j.1 = decode n D ∧ decode n j.2 ⊆ decode n B := by
  simp only [fromParent,Bool.and_eq_true,within_iff]
  exact ⟨fun h => ⟨Subset.antisymm h.1 h.2.1,h.2.2⟩,fun h => ⟨h.1.le,h.1.ge,h.2⟩⟩

def RowFits (n : ℕ) (A B : Finset (Fin n)) (t : PieceRow) :=
  ∃ j ∈ t.2, decode n j.1 = A ∧ decode n j.2 ⊆ B

def ChoicesFor (n : ℕ) (D I : Finset (Fin n)) (P : List PieceRow) :=
  ∃ t ∈ P, RowFits n D I t ∧ RowFits n D (D ∪ I)ᶜ t

theorem options_iff (n : ℕ) (D I : Node) (P : List PieceRow) :
    ¬ (options n D P I).2.isEmpty = true ↔ ChoicesFor n (decode n D) (decode n I) P := by
  have h : ∀ L : List PieceRow, ¬ L.isEmpty = true ↔ ∃ t ∈ L, True := by
    intro L
    cases L <;> simp
  rw [h]
  simp only [options,List.mem_filter,and_true,commonEdge,Bool.and_eq_true,existsHit_iff,
    fromParent_iff,decode_other,ChoicesFor,RowFits]

def askSecond (c : Prices n) (xs : List ℚ) (s : ℚ) (r : Fin n) (K : Nodes)
    (D : Node) (P : List PieceRow) (Q : Nodes) : MenuInput × Nodes :=
  (((((((input c,s),xs),r.val),K),D),P),Q)

theorem second_iff (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) (K : Nodes)
    (hk : readFamily n K ⊆ (ofBands d hn).sets) (D : Node) (hd : (decode n D).Nonempty)
    (P : List PieceRow) (Q : Nodes) (hq : CoversSides (edgeVec n xs) (decode n D) r Q) :
    (second (askSecond c xs s r K D P Q)).1 = true ↔
      ∀ I, Witness.admissible (d := d) hn r (· ∈ readFamily n K) (decode n D) I →
        ChoicesFor n (decode n D) I P := by
  simp only [second,askSecond,replies,normalize_input,Prim.cities_correct,filterInners,
    Bool.not_eq_true',← Bool.not_eq_true,existsHit_iff,List.mem_map,List.mem_filter]
  constructor
  · intro h I hi
    obtain ⟨u,hu,rfl⟩ := hq I hi.1
    have ha := (admissible_iff hn hc hl hx hs r K hk D u hd).mpr hi
    exact (options_iff n D u P).mp (fun he => h ⟨_,⟨u,⟨hu,ha⟩,rfl⟩,he⟩)
  · rintro h ⟨_,⟨u,⟨hu,ha⟩,rfl⟩,he⟩
    exact (options_iff n D u P).mpr (h _ ((admissible_iff hn hc hl hx hs r K hk D u hd).mp ha)) he

end Reservations.Paper
#print axioms Reservations.Paper.second_machine
#print axioms Reservations.Paper.second_iff
