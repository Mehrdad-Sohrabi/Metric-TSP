import CloudThirdCode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Searching two different leading layers

Every pair of owners and each choice of the lower slot is tested. The
same list, with one extra coordinate condition, supplies an advice row.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

abbrev AdviceRow := Owner × Owner × Bool
abbrev AdviceCode := Bool × AdviceRow

def advicePairs (p : Book) : List AdviceRow :=
  p.2.1.2.flatMap fun i => p.2.1.2.flatMap fun l => [(i,l,true),(i,l,false)]

def atLayer (strict : Bool) (n : ℕ) (z : AdviceRow) (k : ℕ) :=
  leading k z.2.1.2.1.2.1 &&
    !settled (k+1) z.1.2.1.2.1 &&
    (!strict || !settled k (markWord n z.1))

def justified (strict : Bool) (n : ℕ) (o : Owner) (z : AdviceRow) :=
  (List.range n).any (atLayer strict n z) &&
    [true,false].any fun b =>
      markWord n o == xorBits n (slotWord z.1 b) (slotWord z.2.1 z.2.2)

def biasCode (p : Book) (o : Owner) : ℚ :=
  if (advicePairs p).any (justified false p.1.1 o) then 291142/1000000 else 497792/1000000

def hintCode (p : Book) (o : Owner) : AdviceCode :=
  firstCode ((advicePairs p).filter (justified true p.1.1 o))

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

theorem both_bits (f : Bool → Bool) : [true,false].any f = true ↔ ∃ b, f b = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩,fun ⟨b,h⟩ => ⟨b,by cases b <;> simp,h⟩⟩

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h

theorem pair_mem (z : AdviceRow) :
    z ∈ advicePairs p ↔ ∃ i l d, (own i,own l,d) = z := by
  simp only [advicePairs,List.mem_flatMap,h.owner_mem,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨l,rfl⟩,(rfl|rfl)⟩
    · exact ⟨i,l,true,rfl⟩
    exact ⟨i,l,false,rfl⟩
  rintro ⟨i,l,d,rfl⟩
  exact ⟨_,⟨i,rfl⟩,_,⟨l,rfl⟩,by cases d <;> simp⟩

include hb
theorem layer_eq (strict : Bool) (i l : J) (d : Bool) :
    (List.range p.1.1).any (atLayer strict p.1.1 (own i,own l,d)) = true ↔
    D.ht l < D.ht i ∧ (strict = false ∨ ¬D.Below (D.ht l) (D.mark i)) := by
  have hs (k : ℕ) : settled (k+1) (own i).2.1.2.1 = true ↔ D.ht i ≤ k := by
    rw [h.left,h.form,query,query_settled (hb _)]
    have t : D.Top (D.ht i) (D.raw (D.p i)) := D.top i true
    exact ⟨fun z => Nat.le_of_lt_succ (D.lower_top t z),
      fun hle j hj => t.1 j (Nat.succ_le_succ hle |>.trans hj)⟩
  simp only [List.any_eq_true,List.mem_range,atLayer,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',h.head_layer hb,h.markWord_eq hb]
  have hm (k : ℕ) := (query_settled (D.mark_below i) k).not
  simp only [← Bool.not_eq_true,hs,query_settled (D.mark_below i),not_le]
  constructor
  · rintro ⟨k,_,⟨eq,lt⟩,z⟩
    subst k
    exact ⟨lt,by simpa using z⟩
  rintro ⟨lt,z⟩
  exact ⟨D.ht l,(D.bound l).trans_le (by rw [h.width];omega),⟨rfl,lt⟩,by simpa using z⟩

include hc
theorem justified_eq (strict : Bool) (j i l : J) (d : Bool) :
    justified strict p.1.1 (own j) (own i,own l,d) = true ↔
    (D.ht l < D.ht i ∧ (strict = false ∨ ¬D.Below (D.ht l) (D.mark i))) ∧
      ∃ b, D.mark j = D.value i b + D.value l d := by
  rw [justified,Bool.and_eq_true,h.layer_eq hb,both_bits]
  apply and_congr Iff.rfl
  apply exists_congr
  intro b
  rw [beq_iff_eq,h.markWord_eq hb,h.slotWord_eq,h.slotWord_eq,h.width,
    query_sum (below_value hb i b) (below_value hb l d)]
  exact query_eq_iff hc (D.mark_below j) (below_sum (below_value hb i b) (below_value hb l d))

theorem biasCode_eq (j : J) : (biasCode p (own j) : ℝ) = D.bias j := by
  have found : (advicePairs p).any (justified false p.1.1 (own j)) = true ↔
      D.Represented (D.mark j) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨z,hz,hj⟩
      obtain ⟨i,l,d,rfl⟩ := (h.pair_mem z).mp hz
      obtain ⟨⟨lt,_⟩,b,eq⟩ := (h.justified_eq hc hb false j i l d).mp hj
      exact ⟨i,l,b,d,lt,eq⟩
    rintro ⟨i,l,b,d,lt,eq⟩
    exact ⟨_,(h.pair_mem _).mpr ⟨i,l,d,rfl⟩,
      (h.justified_eq hc hb false j i l d).mpr ⟨⟨lt,.inl rfl⟩,b,eq⟩⟩
  unfold biasCode bias
  by_cases hu : D.Represented (D.mark j)
  · rw [if_pos (found.mpr hu),if_pos hu]
    norm_num [sig]
  rw [if_neg (found.not.mpr hu),if_neg hu]
  norm_num [q]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.biasCode_eq
