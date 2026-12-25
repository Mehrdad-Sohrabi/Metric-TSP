import CloudThirdCodeWindow
import CloudThirdCodeHint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Span and translate tests at a partial assignment

The pass count is clipped to the actual book width even for malformed
input. On valid input this leaves each requested prefix unchanged.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2100000
set_option maxRecDepth 10400
set_option linter.unusedSectionVars false

def passCount (p : Book) (k : ℕ) :=
  ((List.range p.1.1).filter fun i => decide (i < k)).length

def currentRows (p : Book) (k : ℕ) (v d : Bits) :=
  lanes p (clearRun p v d (passCount p k))

def inSpan (p : Book) (k : ℕ) (v d a : Bits) :=
  divides p.1.1 (currentRows p k v d) a

def nonslotCode (p : Book) (a : Bits) :=
  !(p.2.1.2.any fun i => [true,false].any fun b => a == slotWord i b)

def obstructed (p : Book) (k : ℕ) (L : Rows) (a : Bits) :=
  settled k a && !(divides p.1.1 L a) && p.2.1.1.any (matching p.1.1 L a)

def gateCode (p : Book) (k : ℕ) (v d a : Bits) (i : Owner) : ℚ :=
  let L := currentRows p k v d
  if [true,false].any (fun b => obstructed p k L (shiftSlot p.1.1 a i b)) then 0 else
    if [true,false].any (fun b => divides p.1.1 L (shiftSlot p.1.1 a i b)) then 1/2 else 1/4

private theorem passCount_aux (k n : ℕ) (h : k ≤ n) :
    (List.range n).filter (fun i => decide (i < k)) = List.range k := by
  induction n,h using Nat.le_induction with
  | base =>
    exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
  | succ n hn ih => simp [List.range_succ,ih,hn.not_gt]

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {a : A} {x : Mask A} {v d : Bits} {s : J → Bool} {k : ℕ}

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hx : CorrectMask D p v x)
    (hs : ∀ j, d.contains (own j).1.1 = s j) (hk : k ≤ D.n)
include h hc hb

theorem nonslotCode_iff (ha : D.Below D.n a) :
    nonslotCode p (queryAt D D.n a) = true ↔ D.Nonslot a := by
  simp only [nonslotCode,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,h.owner_mem,
    List.mem_cons,List.not_mem_nil,or_false,beq_iff_eq]
  constructor
  · intro notfound j b eq
    apply notfound
    exact ⟨_,⟨j,rfl⟩,b,by cases b <;> simp,by rw [h.slotWord_eq,eq]⟩
  rintro no ⟨_,⟨j,rfl⟩,b,_,eq⟩
  rw [h.slotWord_eq] at eq
  exact no j b ((query_eq_iff hc ha (below_value hb j b)).mp eq)

include hx hs hk
theorem inSpan_iff (ha : D.Below D.n a) :
    inSpan p k v d (queryAt D D.n a) = true ↔ a ∈ D.L x s k := by
  have form (i : I) : eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1 := by
    rw [h.form,query]
    exact hx _ (hb i)
  have sep : Separated D (D.run x s k) := by
    rw [D.run_eq_runR]
    exact separated_runR _ _ _ _ _
  unfold inSpan currentRows passCount
  rw [passCount_aux k p.1.1 (by rw [h.width];omega),List.length_range]
  exact h.divides_iff hc hb (h.clearRun_spec hc hb form hs k) sep ha

theorem obstructed_iff (ha : D.Below D.n a) :
    obstructed p k (currentRows p k v d) (queryAt D D.n a) = true ↔
      D.Below k a ∧ a ∉ D.L x s k ∧ ∃ i, a + D.raw i ∈ D.L x s k := by
  have add (i : I) : matching p.1.1 (currentRows p k v d) (queryAt D D.n a) (row i) = true ↔
      a+D.raw i ∈ D.L x s k := by
    have eq : xorBits p.1.1 (queryAt D D.n a) (row i).2.1 = queryAt D D.n (a+D.raw i) := by
      rw [h.form,query,h.width,query_sum ha (hb i)]
    rw [matching,eq]
    exact h.inSpan_iff hc hb hx hs hk (below_sum ha (hb i))
  have span := h.inSpan_iff hc hb hx hs hk ha
  unfold inSpan at span
  simp only [obstructed,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,span,
    query_settled ha,List.any_eq_true,h.rows.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨⟨low,no⟩,_,⟨i,rfl⟩,m⟩
    exact ⟨low,no,i,(add i).mp m⟩
  rintro ⟨low,no,i,m⟩
  exact ⟨⟨low,no⟩,_,⟨i,rfl⟩,(add i).mpr m⟩

theorem gateCode_eq (ha : D.Below D.n a) (i : J) :
    (gateCode p k v d (queryAt D D.n a) (own i) : ℝ) = D.gate k a i (D.L x s k) := by
  have block : [true,false].any (fun b =>
      obstructed p k (currentRows p k v d) (shiftSlot p.1.1 (queryAt D D.n a) (own i) b)) = true ↔
      D.blocked k a i (D.L x s k) := by
    rw [both_bits,blocked]
    refine exists_congr fun b => ?_
    rw [h.shiftSlot_eq hb ha,h.obstructed_iff hc hb hx hs hk (below_sum ha (below_value hb i b))]
    simp only [exists_and_left]
  have reach : [true,false].any (fun b =>
      divides p.1.1 (currentRows p k v d) (shiftSlot p.1.1 (queryAt D D.n a) (own i) b)) = true ↔
      D.reached a i (D.L x s k) := by
    rw [both_bits,reached]
    refine exists_congr fun b => ?_
    rw [h.shiftSlot_eq hb ha]
    exact h.inSpan_iff hc hb hx hs hk (below_sum ha (below_value hb i b))
  simp only [gateCode,gate,block,reach]
  split_ifs <;> norm_num

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.gateCode_eq
