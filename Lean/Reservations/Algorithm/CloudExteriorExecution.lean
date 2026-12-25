import CloudExteriorTourSlots
import CloudExteriorBoard
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Wire the operation table to the two selected labels and the
explicit side repair. No higher-cost arbitrary tie-breaking is used. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Panel Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1620000
set_option maxRecDepth 8500

def low (n : ℕ) (cs : List ℚ) (A : List Pair) :=
  choose (fun e => -(entry n cs e)) A (0,0)

def second (A : List Pair) (e : Pair) :=
  (A.filter fun f => decide (f ≠ e)).getD 0 e

variable {n : ℕ} {cs : List ℚ} {A : List Pair}

theorem choose_labels {D : Finset (Label (n+1))} (data : Ordered D.val A) (ne : D.Nonempty) :
    ∃ e ∈ D, low n cs A = code e ∧ (∀ a ∈ D, edgeVec (n+1) cs e ≤ edgeVec (n+1) cs a) ∧
    ∃ f, second A (low n cs A) = code f ∧ (D.card ≠ 1 → f ∈ D ∧ f ≠ e) := by
  have nz : A ≠ [] := fun h => by
    have pos := card_pos.mpr ne
    rw [←data.length,h] at pos
    exact Nat.not_lt_zero _ pos
  obtain ⟨mem,best⟩ := choose_spec (fun e => -(entry n cs e)) A (0,0) nz
  obtain ⟨e,he,eq⟩ := (data.member _).mp mem
  change code e = low n cs A at eq
  refine ⟨e,he,eq.symm,?_,?_⟩
  · intro a ha
    have h := neg_le_neg_iff.mp (best (code a) ((data.member _).mpr ⟨a,ha,rfl⟩))
    rw [←entry_real,←entry_real,eq]
    exact Rat.cast_le.mpr h
  let B := A.filter fun f => decide (f ≠ code e)
  by_cases empty : B = []
  · refine ⟨e,?_,?_⟩
    · rw [second,←eq,show A.filter _ = [] from empty]; rfl
    have one : D = {e} := by
      ext f
      rw [mem_singleton]
      constructor
      · intro hf
        have h := List.filter_eq_nil_iff.mp empty (code f) ((data.member _).mpr ⟨f,hf,rfl⟩)
        exact code_injective _ (by simpa using h)
      rintro rfl
      exact he
    simp [one]
  have hh : B.getD 0 (code e) ∈ B := by
    cases eqB : B with
    | nil => exact (empty eqB).elim
    | cons x B => simp [List.getD_eq_getElem?_getD]
  obtain ⟨hm,hne⟩ := List.mem_filter.mp hh
  obtain ⟨f,hf,hg⟩ := (data.member _).mp hm
  refine ⟨f,?_,fun _ => ⟨hf,?_⟩⟩
  · rw [←eq];exact hg.symm
  exact fun h => of_decide_eq_true hne (hg.symm.trans (congrArg code h))

abbrev Bundle := Line × Edit × Pattern
def oldAt (book : List Pair) (b : Bundle) :=
  book.filter (inward b.1.2.1 b.2.1.2.1)

def slotAt (book : List Pair) (b : Bundle) (z : Position) :=
  slot (decide ((oldAt book b).length = 1)) b.2.1.2.2.1 b.2.2 z

def deletedAt (book : List Pair) (z : Position) (b : Bundle) :=
  if slotAt book b z = .idle then [] else oldAt book b

def addedAt (n : ℕ) (cs : List ℚ) (book : List Pair) (z : Position) (b : Bundle) :=
  let Y := repairs n cs b.1.2.1 b.2.1.2.1 b.1.1 Column.rho book
  let L := oldAt book b
  let e := low n cs L
  match slotAt book b z with
  | .idle => []
  | .hold => Y
  | .keep => Y ++ [e]
  | .second => Y ++ [second L e]
  | .swap => Y ++ [b.2.1.2.2.2]

def holdsAt (book : List Pair) (z : Position) (b : Bundle) :=
  decide (slotAt book b z = .hold)

variable {book : List Pair} {P U : Cell} {K : Cells} {s : ℚ} {b : Bool} {V : Pattern}
  {G : Edges (n+1)} {W : Finset (Label (n+1))} {x : Vec (n+1)}
  {e f g : Label (n+1)}
local notation "M" => members (n+1)
local notation "c" => edgeVec (n+1) cs

def RunsMove (n : ℕ) (cs : List ℚ) (book : List Pair) (B : Bundle) (z : Position)
    (m : Move (n+1)) : Prop :=
  Ordered m.del (deletedAt book z B) ∧ Ordered m.add (addedAt n cs book z B) ∧
    holdsAt book z B = m.hold ∧ (m.hold → low n cs (oldAt book B) = code m.edge)

theorem instructions (d : Lottery G W (M P) (M U) c x)
    (old : Ordered d.t.L.val (book.filter (inward P U)))
    (rep : Ordered d.t.A (repairs n cs P U s Column.rho book))
    (first : low n cs (book.filter (inward P U)) = code e)
    (next : second (book.filter (inward P U)) (code e) = code f)
    (z : Position) :
    RunsMove n cs book ((s,P,K),act U b (code g),V) z
      (d.t.move (perform e f g (decide (d.t.L.card = 1)) b V z)) := by
  have one (a : Label (n+1)) : Ordered ({a} : Edges (n+1)) [code a] := ⟨[a],rfl,rfl⟩
  have zero : Ordered (0 : Edges (n+1)) [] := ⟨[],rfl,rfl⟩
  simp only [RunsMove,deletedAt,addedAt,holdsAt,oldAt,slotAt,act,first,next,old.length,perform]
  cases slot (decide (d.t.L.card = 1)) b V z with
  | idle => exact ⟨zero,zero,rfl,by simp [useOp,Panel.move]⟩
  | hold => exact ⟨old,rep,rfl,fun _ => rfl⟩
  | keep => exact ⟨old,rep.append (one e),rfl,by simp [useOp,Panel.move]⟩
  | second => exact ⟨old,rep.append (one f),rfl,by simp [useOp,Panel.move]⟩
  | swap => exact ⟨old,rep.append (one g),rfl,by simp [useOp,Panel.move]⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.choose_labels
#print axioms Reservations.Exterior.Code.instructions
