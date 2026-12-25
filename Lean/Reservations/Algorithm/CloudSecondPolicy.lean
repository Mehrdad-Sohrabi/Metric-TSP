import CloudSecondSpan
import Reservations.PaperRule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Ascending selection with explicit exception predicates.  Both passes use
the same coordinate tests and signed quotient decoder. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

abbrev Policy := Book → Bits → Owner → Bool → Bool
abbrev Trial := (Book × Bits) × Bits

def markWord (n : ℕ) (a : Owner) := xorBits n a.2.1.2.1 a.2.2.2.1

def matching (n : ℕ) (L : Rows) (u : Bits) (i : Row) :=
  divides n L (xorBits n u i.2.1)

def clearPolicy (p : Book) (P : Bits) (a : Owner) (_ : Bool) : Bool :=
  !(p.2.1.1.any (matching p.1.1 (lanes p P) (markWord p.1.1 a)))

def qualifies (f : Policy) (t : Trial) (P : Bits) (k : ℕ) (a : Owner) :=
  let p := t.1.1
  leading k a.2.1.2.1 && !markedOn p.1.1 t.1.2 a &&
    !(divides p.1.1 (lanes p P) (markWord p.1.1 a)) && f p P a (t.2.contains a.1.1)

def addPins (f : Policy) (t : Trial) (P : Bits) (k : ℕ) : Bits :=
  P ++ (t.1.1.2.1.2.filter (qualifies f t P k)).map (designated true t.2)

def policyRun (f : Policy) (p : Book) (v d : Bits) (k : ℕ) :=
  (List.range k).foldl (addPins f ((p,v),d)) []

def clearRun (p : Book) (v d : Bits) (k : ℕ) := policyRun clearPolicy p v d k

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {S : Finset I} {P v d : Bits} {x : Mask A} {s : J → Bool} {f : Policy}
    {ok : J → Bool → Finset I → Prop}

theorem separated_runR (D : System I J A) (ok : J → Bool → Finset I → Prop)
    (x : Mask A) (s : J → Bool) (k : ℕ) : Separated D (D.runR ok x s k) := by
  apply separated_of_slots s
  induction k with
  | zero => simp [System.runR]
  | succ k ih =>
    cases h : D.owner k with
    | none => rw [D.runR_empty ok x s h]; exact ih
    | some j =>
      obtain rfl := (D.owner_eq k j).mp h
      rw [D.runR_step]
      split
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact ⟨j,rfl⟩
        exact ih i hi
      exact ih

theorem separated_run (D : System I J A) (x : Mask A) (s : J → Bool) (k : ℕ) :
    Separated D (D.run x s k) := by
  rw [D.run_eq_runR]
  exact separated_runR D _ x s k

theorem runR_mem (D : System I J A) (ok : J → Bool → Finset I → Prop)
    (x : Mask A) (s : J → Bool) (k : ℕ) (i : I) :
    i ∈ D.runR ok x s (k+1) ↔ i ∈ D.runR ok x s k ∨
      ∃ j, D.ht j = k ∧ (x (D.mark j) = 0 ∧ D.mark j ∉ pins D.raw (D.runR ok x s k) ∧
        ok j (s j) (D.runR ok x s k)) ∧ D.slot j (s j) = i := by
  cases h : D.owner k with
  | none => simp only [D.runR_empty ok x s h, ← D.owner_eq,h,reduceCtorEq,false_and,
      exists_false,or_false]
  | some j =>
    obtain rfl := (D.owner_eq k j).mp h
    rw [D.runR_step]
    simp only [D.inj.eq_iff,exists_eq_left]
    change _ ↔ i ∈ D.runR ok x s (D.ht j) ∨ D.AllowedR ok x s j ∧ D.slot j (s j) = i
    split
    · next a => simp [a,or_comm,eq_comm]
    next a => simp [a]

namespace Reads
variable (h : Reads p D e B edge w r row own)
include h

theorem markWord_eq (hb : ∀ i,D.Below D.n (D.raw i)) (j : J) :
    markWord p.1.1 (own j) = queryAt D D.n (D.mark j) := by
  rw [markWord,h.left,h.right,h.form,h.form,h.width,query,query,query_sum (hb _) (hb _)]
  rfl

theorem matched (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hq : ∀ i, (row i).1 ∈ P ↔ i ∈ S) (hs : Separated D S) (j : J) (i : I) :
    matching p.1.1 (lanes p P) (markWord p.1.1 (own j)) (row i) = true ↔
      D.mark j + D.raw i ∈ pins D.raw S := by
  have ha : D.Below D.n (D.mark j) := below_sum (hb _) (hb _)
  have eq : xorBits p.1.1 (markWord p.1.1 (own j)) (row i).2.1 =
      queryAt D D.n (D.mark j+D.raw i) := by
    rw [h.markWord_eq hb,h.form,h.width,query,query_sum ha (hb _)]
  rw [matching,eq,h.divides_iff hc hb hq hs (below_sum ha (hb _))]

theorem clearPolicy_eq (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hq : ∀ i, (row i).1 ∈ P ↔ i ∈ S) (hs : Separated D S) (j : J) (b : Bool) :
    clearPolicy p P (own j) b = true ↔ ∀ i,D.mark j + D.raw i ∉ pins D.raw S := by
  simp only [clearPolicy,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,h.rows.mem_iff,
    List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · intro hn i hi
    exact hn ⟨_,⟨i,rfl⟩,(h.matched hc hb hq hs _ _).mpr hi⟩
  rintro no ⟨_,⟨i,rfl⟩,hm⟩
  exact no i ((h.matched hc hb hq hs _ _).mp hm)

theorem inactive (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1) (j : J) :
    markedOn p.1.1 v (own j) = false ↔ x (D.mark j) = 0 := by
  rw [markedOn,h.left,h.right,System.mark,marked,map_add]
  have h₁ := hx (D.p j)
  have h₂ := hx (D.v j)
  rcases binary (x (D.raw (D.p j))) with u|u <;>
    rcases binary (x (D.raw (D.v j))) with t|t <;>
    cases e₁ : eval p.1.1 v (row (D.p j)).2.1 <;> cases e₂ : eval p.1.1 v (row (D.v j)).2.1 <;>
      simp [e₁,e₂,u,t,double_zero] at h₁ h₂ ⊢

theorem chosen (hsd : ∀ j, d.contains (own j).1.1 = s j) (j : J) :
    designated true d (own j) = (row (D.slot j (s j))).1 := by
  rw [designated,hsd,h.left,h.right,slot]
  cases s j <;> rfl

theorem head_layer (hb : ∀ i,D.Below D.n (D.raw i)) (j : J) (k : ℕ) :
    leading k (own j).2.1.2.1 = true ↔ D.ht j = k := by
  rw [h.left,h.form,query,query_leading (hb _)]
  have t : D.Top (D.ht j) (D.raw (D.p j)) := D.top j true
  exact ⟨D.unique_top t,fun he => he ▸ t⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.clearPolicy_eq

