import CloudSecondQuotient
import Reservations.PaperBridge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A sheet of tests for the selective comparison. A clause is indexed by an
owner and a designation and blocks the addition when every row of the clause
is in the current pin span. Witnesses and opposite tests give unit clauses. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

abbrev Clause := (ℕ × Bool) × Rows
abbrev Sheet := List Clause

def blocked (n : ℕ) (L : Rows) (key : ℕ × Bool) (c : Clause) :=
  c.1 == key && c.2.all (divides n L)

def allows (q : Sheet) (p : Book) (P : Bits) (a : Owner) (b : Bool) :=
  !(q.any (blocked p.1.1 (lanes p P) (a.1.1,b)))

def selectiveRun (q : Sheet) (p : Book) (v d : Bits) (k : ℕ) :=
  policyRun (allows q) p v d k

def selectivePair (solve : JoinSolver) (q : Sheet) (p : Book) (v d : Bits) : Rows :=
  quotientPair solve p v (selectiveRun q p v d p.1.1)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {S : Finset I} {P v d : Bits} {x : Mask A} {s : J → Bool}
    {q : Sheet} {R : PaperTests J A}

def Prohibited (D : System I J A) (R : PaperTests J A) (j : J) (b : Bool) (H : Finset A) :=
  H ∈ R.excl j ∨ (∃ a ∈ R.wit j b, H = {a}) ∨ ∃ c ∈ R.opp j b, H = {D.mark j + c}

def Words (D : System I J A) (H : Finset A) (U : Rows) : Prop :=
  (∀ a ∈ H, D.Below D.n a) ∧ ∀ u, u ∈ U ↔ ∃ a ∈ H, u = queryAt D D.n a

def Expresses (q : Sheet) (D : System I J A) (own : J → Owner) (R : PaperTests J A) : Prop :=
  ∀ j b,
    (∀ H, Prohibited D R j b H → ∃ U, (((own j).1.1,b),U) ∈ q ∧ Words D H U) ∧
    (∀ U, (((own j).1.1,b),U) ∈ q → ∃ H, Prohibited D R j b H ∧ Words D H U)

theorem not_blocked (j : J) (b : Bool) :
    D.paperRule R j b S ↔
      ¬ ∃ H, Prohibited D R j b H ∧ (H : Set A) ⊆ pins D.raw S := by
  constructor
  · rintro ⟨he,hw,ho⟩ ⟨H,hh,hl⟩
    rcases hh with h|⟨a,h,rfl⟩|⟨c,h,rfl⟩
    · exact he H h hl
    · exact hw a h (hl (mem_singleton_self _))
    exact ho c h (hl (mem_singleton_self _))
  intro h
  refine ⟨fun H hi hm => h ⟨H,.inl hi,hm⟩,?_,?_⟩
  · intro a ha he
    exact h ⟨{a},.inr (.inl ⟨a,ha,rfl⟩),by rw [coe_singleton,Set.singleton_subset_iff]; exact he⟩
  intro c hc he
  exact h ⟨{_},.inr (.inr ⟨c,hc,rfl⟩),by rw [coe_singleton,Set.singleton_subset_iff]; exact he⟩

namespace Reads
section
variable (h : Reads p D e B edge w r row own)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hq : ∀ i,(row i).1 ∈ P ↔ i ∈ S) (hs : Separated D S)
include h hc hb hq hs

theorem all_divides {H : Finset A} {U : Rows} (hw : Words D H U) :
    U.all (divides p.1.1 (lanes p P)) = true ↔ (H : Set A) ⊆ pins D.raw S := by
  rw [List.all_eq_true]
  constructor
  · intro ht a ha
    exact (h.divides_iff hc hb hq hs (hw.1 _ ha)).mp
      (ht _ ((hw.2 _).mpr ⟨_,ha,rfl⟩))
  intro ht u hu
  obtain ⟨a,ha,rfl⟩ := (hw.2 _).mp hu
  exact (h.divides_iff hc hb hq hs (hw.1 _ ha)).mpr (ht ha)

theorem allows_iff (hr : Expresses q D own R) (j : J) (b : Bool) :
    allows q p P (own j) b = true ↔ D.paperRule R j b S := by
  rw [allows,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,not_blocked]
  apply not_congr
  simp only [blocked,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨key,U⟩,hu,rfl,hU⟩
    obtain ⟨H,hh,hw⟩ := (hr j b).2 U hu
    exact ⟨H,hh,(h.all_divides hc hb hq hs hw).mp hU⟩
  rintro ⟨H,hh,hl⟩
  obtain ⟨U,hu,hw⟩ := (hr j b).1 H hh
  exact ⟨_,hu,rfl,(h.all_divides hc hb hq hs hw).mpr hl⟩

end
theorem selectiveRun_spec (h : Reads p D e B edge w r row own)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (hsd : ∀ j, d.contains (own j).1.1 = s j)
    (hr : Expresses q D own R) (k : ℕ) (i : I) :
    (row i).1 ∈ selectiveRun q p v d k ↔ i ∈ D.runR (D.paperRule R) x s k :=
  h.policyRun_spec hc hb hx hsd (f:=allows q) (fun hq hs => h.allows_iff hc hb hq hs hr) k i

variable {solve : JoinSolver} {u : I → ℝ} {t m₀ : J → ℝ}
theorem selectivePair_spec (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (hsd : ∀ j, d.contains (own j).1.1 = s j)
    (hr : Expresses q D own R) (sound : D.SoundRule (D.paperRule R)) :
    ∃ z ∈ selectivePair solve q p v d, ∃ y : Mask A, Encoded D row z y ∧
      D.evaluation u r t m₀ (selectionPrice (D.LR (D.paperRule R) x s D.n) x) ≤
        D.val u r t m₀ y := by
  have low : D.n ≤ p.1.1 := by rw [h.width]; omega
  have eq (i : I) := h.selectiveRun_spec hc hb hx hsd hr p.1.1 i
  simp only [runR_full D _ x s p.1.1 low] at eq
  exact h.quotientPair_spec hs hg hc hb hx eq (separated_runR D _ x s _)
    (D.final_selectionR _ sound x s)

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.selectivePair_spec

