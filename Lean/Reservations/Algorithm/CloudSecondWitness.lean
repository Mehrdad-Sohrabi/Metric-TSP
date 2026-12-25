import CloudSecondWords
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A doubly represented mark selects one of two representations, or the
two forced witnesses and, in the two exceptional cases, a coin-selected third. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

set_option linter.unusedSectionVars false
abbrev PairWords := (Bits × Bits) × (Bits × Bits) × Bool

def splitWords (p : Book) (j : Owner) : PairWords :=
  let d := firstSide p j
  let u := (occurrence p j d).2
  let v := (occurrence p j (!d)).2
  ((slotWord u.1 d,slotWord u.2.1 u.2.2),
   (slotWord v.1 (!d),slotWord v.2.1 v.2.2),hasDouble p u.1)

def extras (S : Rows) (h : PairWords) : Rows :=
  let u := h.1.1
  let A := h.1.2
  let v := h.2.1.1
  let B := h.2.1.2
  if sameRows S [u,v] then []
  else if sameRows S [A,B] && !h.2.2 then [u]
  else if sameRows S [u,B] && h.2.2 then [A]
  else if sameRows S [v,A] && h.2.2 then [B]
  else []

def chooseWords (S : Rows) (h : PairWords) (extra : Bool) : Rows :=
  let P := [h.1.1,h.1.2]
  let Q := [h.2.1.1,h.2.1.2]
  if insideRows S P then P
  else if insideRows S Q then Q
  else if extra then extras S h ++ S else S

def witnessWords (p : Book) (π : Reduction) (j : Owner) (b extra : Bool) :=
  if hasDouble p j then chooseWords (requiredSlots p π j b) (splitWords p j) extra else []

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {j : J} {S : Finset A} {U : Rows} {π : Reduction} {δ : D.Descending}

def twin (h : D.Doubled j) : PairWords :=
  let word := fun i d => queryAt D D.n (D.value i d)
  ((word h.i h.d,word h.k h.b),(word h.i (!h.d),word h.l h.c),decide (D.Double h.i))

theorem Reads.splitWords_eq (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hh : D.Distinct) (g : D.Doubled j) :
    splitWords p (own j) = twin g := by
  have test : hasDouble p (own g.i) = decide (D.Double g.i) := by
    rw [Bool.eq_iff_iff,h.hasDouble_iff hc hb,decide_eq_true_eq]
  simp only [splitWords,h.firstSide_eq hc hb hh g,h.occurrence_eq hc hb hh g.lt g.left,
    h.occurrence_eq hc hb hh g.lt' g.right,twin,h.slotWord_eq,test]

theorem extras_eq (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hw : Words D S U) (g : D.Doubled j) :
    extras U (twin g) = match g.supplement S with
      | none => []
      | some (l,d) => [queryAt D D.n (D.value l d)] := by
  have a := below_value hb g.i g.d
  have b := below_value hb g.k g.b
  have c := below_value hb g.i (!g.d)
  have d := below_value hb g.l g.c
  simp only [extras,twin,Doubled.supplement,Doubled.partners,hw.same hc (Words.duo a c),
    hw.same hc (Words.duo b d),hw.same hc (Words.duo a d),hw.same hc (Words.duo c b),
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  split_ifs <;> simp only [*,↓reduceIte]

theorem chooseWords_eq (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hw : Words D S U) (g : D.Doubled j) {ω : TrialWords J} {ds ex : Bool}
    (he : ex = true ↔ TrialWords.includeExtra ω j ds) :
    Words D (g.witnesses S ω ds) (chooseWords U (twin g) ex) := by
  have a := below_value hb g.i g.d
  have b := below_value hb g.k g.b
  have c := below_value hb g.i (!g.d)
  have d := below_value hb g.l g.c
  have p : Words D g.firstPair [(twin g).1.1,(twin g).1.2] := Words.duo a b
  have q : Words D g.otherPair [(twin g).2.1.1,(twin g).2.1.2] := Words.duo c d
  simp only [Doubled.witnesses,chooseWords,hw.inside hc p,hw.inside hc q,he,extras_eq hc hb hw]
  split
  · exact p
  split
  · exact q
  cases g.supplement S with
  | none => simp only [List.nil_append,ite_self]; exact hw
  | some z =>
    obtain ⟨l,e⟩ := z
    dsimp only
    split
    · exact Words.cons (below_value hb l e) hw
    exact hw

theorem Reads.witnessWords_eq (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hh : D.Distinct) (hπ : Reflects π D own δ)
    {ω : TrialWords J} {ds ex : Bool} (he : ex = true ↔ TrialWords.includeExtra ω j ds) :
    Words D ((δ.tests hh ω).wit j ds) (witnessWords p π (own j) ds ex) := by
  simp only [witnessWords,h.hasDouble_iff hc hb,Descending.tests]
  by_cases hd : D.Double j
  · simp only [hd,↓reduceDIte,ite_true]
    rw [h.splitWords_eq hc hb hh (D.doubled hh hd).some]
    exact chooseWords_eq hc hb (h.requiredSlots_iff hb hc hπ j ds) _ he
  simp [hd,Words]

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.witnessWords_eq
