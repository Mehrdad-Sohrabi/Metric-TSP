import CloudThirdSum
import CloudThirdCodeUpper
import CloudSecondQuotient
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Four simultaneous choices suffice at each index. The comparison between
their rational costs is deterministic, including ties. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false

abbrev Record := Bits × Bits
abbrev Rater := Book → ℕ → Record → ℚ

def coinSet (p : Book) (k : ℕ) :=
  (p.2.1.2.filter fun i => leading k i.2.1.2.1).map fun i => i.1.1

def alter (p : Book) (z : Record) (k : ℕ) (a b : Bool) : Record :=
  (if a then xorBits p.1.1 z.1 [k] else z.1,
   if b then xorBits p.1.1 z.2 (coinSet p k) else z.2)

def cheaper (f : Rater) (p : Book) (k : ℕ) (z w : Record) :=
  if decide (f p k z < f p k w) then z else w

def advance (f : Rater) (p : Book) (z : Record) (k : ℕ) :=
  let q := cheaper f p (k+1)
  q (q (alter p z k false false) (alter p z k false true))
    (q (alter p z k true false) (alter p z k true true))

def solveTo (f : Rater) (p : Book) (k : ℕ) : Record :=
  (List.range k).foldl (advance f p) ([],[])

def runWith (f : Rater) (solve : JoinSolver) (p : Book) :=
  (List.range (p.1.1+1)).flatMap fun k =>
    let z := solveTo f p k
    clearTrials solve p z.1 z.2

theorem cheaper_either (f : Rater) (p : Book) (k : ℕ) (z w : Record) :
    cheaper f p k z w = z ∨ cheaper f p k z w = w := by
  unfold cheaper
  split <;> simp

theorem cheaper_le (f : Rater) (p : Book) (k : ℕ) (z w : Record) :
    f p k (cheaper f p k z w) ≤ f p k z ∧ f p k (cheaper f p k z w) ≤ f p k w := by
  unfold cheaper
  simp only [decide_eq_true_eq]
  split
  next h => exact ⟨le_rfl,h.le⟩
  next h => exact ⟨le_of_not_gt h,le_rfl⟩

theorem advance_le (f : Rater) (p : Book) (z : Record) (k : ℕ) (a b : Bool) :
    f p (k+1) (advance f p z k) ≤ f p (k+1) (alter p z k a b) := by
  have h := cheaper_le f p (k+1)
    (cheaper f p (k+1) (alter p z k false false) (alter p z k false true))
    (cheaper f p (k+1) (alter p z k true false) (alter p z k true true))
  have h₁ := cheaper_le f p (k+1) (alter p z k false false) (alter p z k false true)
  have h₂ := cheaper_le f p (k+1) (alter p z k true false) (alter p z k true true)
  cases a <;> cases b
  · exact h.1.trans h₁.1
  · exact h.1.trans h₁.2
  · exact h.2.trans h₂.1
  exact h.2.trans h₂.2

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {u : I → ℝ} {r t w : J → ℝ}
    {row : I → Row} {own : J → Owner}
variable {v d : Bits} {x : Mask A} {s : J → Bool}

theorem mask_zero (D : System I J A) (p : Book) : CorrectMask D p [] 0 := by
  intro a _
  simp [eval,support,hit]

theorem mask_switch (hx : CorrectMask D p v x) {k : ℕ} (hk : k < p.1.1) :
    CorrectMask D p (xorBits p.1.1 v [k]) (x + D.test k) := by
  intro a ha
  have e : eval p.1.1 (xorBits p.1.1 v [k]) (queryAt D D.n a) =
      (eval p.1.1 v (queryAt D D.n a) ^^ eval p.1.1 [k] (queryAt D D.n a)) := by
    have comm (z : Bits) :
        eval p.1.1 z (queryAt D D.n a) = eval p.1.1 (queryAt D D.n a) z := by
      simp only [eval,hit,support,List.filter_filter]
      rw [show (fun i => (queryAt D D.n a).contains i && z.contains i) =
        (fun i => z.contains i && (queryAt D D.n a).contains i) from funext (fun _ => Bool.and_comm ..)]
    rw [comm,eval_add,comm v,comm [k]]
  have e₁ : eval p.1.1 [k] (queryAt D D.n a) = (queryAt D D.n a).contains k := by
    rw [eval,support_single _ _ hk,hit_cons]
    simp [hit]
  rw [e,e₁,LinearMap.add_apply]
  have h := hx a ha
  have h' := query_contains ha k
  rcases binary (x a) with e|e <;> rcases binary (D.test k a) with f|f <;>
    cases u₀ : eval p.1.1 v (queryAt D D.n a) <;> cases t₀ : (queryAt D D.n a).contains k <;>
      rw [t₀] at h' <;> simp [u₀,e,f,double_zero] at h h' ⊢

namespace Reads
variable (h : Reads p D e B edge (D.ordinary u r t) w row own)
include h

theorem coinSet_spec (hb : ∀ i, D.Below D.n (D.raw i)) (j : J) (k : ℕ) :
    (coinSet p k).contains (own j).1.1 = true ↔ D.ht j = k := by
  simp only [coinSet,List.contains_iff_mem,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨a,⟨ha,ka⟩,he⟩
    obtain ⟨l,rfl⟩ := (h.owner_mem a).mp ha
    rw [h.coin,h.coin] at he
    obtain rfl : l = j := e.injective (Fin.ext (Nat.add_left_cancel he))
    exact (h.head_layer hb _ _).mp ka
  intro eq
  exact ⟨own j,⟨(h.owner_mem _).mpr ⟨j,rfl⟩,(h.head_layer hb _ _).mpr eq⟩,rfl⟩

theorem turn_spec (hb : ∀ i, D.Below D.n (D.raw i)) (hs : ∀ j, d.contains (own j).1.1 = s j)
    (k : ℕ) (j : J) :
    (xorBits p.1.1 d (coinSet p k)).contains (own j).1.1 = D.turn k s j := by
  have h₀ : (own j).1.1 < p.1.1 := by rw [h.coin,h.width]; exact Nat.add_lt_add_left (e j).isLt _
  have e₀ : (xorBits p.1.1 d (coinSet p k)).contains (own j).1.1 =
      (d.contains (own j).1.1 ^^ (coinSet p k).contains (own j).1.1) := by
    apply Bool.eq_iff_iff.mpr
    simp [xorBits,h₀]
  rw [e₀,hs]
  by_cases he : D.ht j = k
  · subst k
    rw [(h.coinSet_spec hb j _).mpr rfl,D.turn_eq]
    simp [Selection.flip]
  have hn : (coinSet p k).contains (own j).1.1 = false :=
    Bool.eq_false_iff.mpr ((h.coinSet_spec hb _ _).not.mpr he)
  rw [hn,Bool.xor_false,turn]
  cases ho : D.owner k with
  | none => rfl
  | some i =>
    have ne : j ≠ i := fun h' => he (h'.symm ▸ (D.owner_eq _ _).mp ho)
    simp [Selection.flip,ne]
end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.turn_spec
