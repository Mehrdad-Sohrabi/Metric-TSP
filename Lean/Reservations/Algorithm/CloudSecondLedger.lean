import CloudSecondRun
import CloudCoverJoinQuotient
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Representatives are chosen by the first successful comparison with an ordinary
row.  A pinned or positive-mask term contributes zero irrespective of the fallback. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

def representative (p : Book) (P : Bits) (a : Owner) : ℕ :=
  ((p.2.1.1.filter (matching p.1.1 (lanes p P) (markWord p.1.1 a))).headD a.2.1).1

def promised (p : Book) (v P : Bits) (i : Row) (a : Owner) : ℚ :=
  if representative p P a == i.1 then
    if divides p.1.1 (lanes p P) (markWord p.1.1 a) then 0 else
      if !markedOn p.1.1 v a then a.1.2 else 0
  else 0

def ledger (p : Book) (v P : Bits) (i : Row) : ℚ :=
  (if divides p.1.1 (lanes p P) i.2.1 then 0 else
    if !(eval p.1.1 v i.2.1) then i.2.2 else 0) +
  (p.2.1.2.map (promised p v P i)).sum

def magnitude (r : ℚ) := if r < 0 then 0-r else r

def penalty (p : Book) (v P : Bits) :=
  1 + 2 * (p.2.1.1.map fun i => magnitude (ledger p v P i)).sum

def charged (p : Book) (v P : Bits) (i : Row) : ℚ :=
  ledger p v P i - if P.contains i.1 then penalty p v P else 0

def priced (p : Book) (v P : Bits) : List Item :=
  p.2.2.map fun a => (a.1.1,a.1.2,charged p v P a.2)

noncomputable section
open scoped Classical
open SignedJoin.Layout

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {S : Finset I} {P v : Bits} {x : Mask A} {o : J → I}

namespace Reads
variable (h : Reads p D e B edge w r row own)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hq : ∀ i, (row i).1 ∈ P ↔ i ∈ S) (hs : Separated D S)
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (ho : ∀ j, representative p P (own j) = (row (o j)).1)
include h

theorem priced_items (v P : Bits) :
    Lists (priced p v P) (B.item (fun a => charged p v P (row (edge a)))) :=
  h.links.map (fun a => (a.1.1,a.1.2,charged p v P a.2))

include hc hb hq hs

theorem representative_row (sel : Parity.Selection D.raw D.p D.v x S) (j : J) :
    ∃ i, representative p P (own j) = (row i).1 ∧
      (x (D.mark j) = 0 → D.mark j ∉ pins D.raw S → D.raw i - D.mark j ∈ pins D.raw S) := by
  have eq (i : I) : D.raw i - D.mark j = D.mark j + D.raw i := by
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (double_zero (D.mark j)),add_comm]
  let test := matching p.1.1 (lanes p P) (markWord p.1.1 (own j))
  have hm (i : I) : test (row i) = true ↔ D.raw i - D.mark j ∈ pins D.raw S := by
    rw [eq]; exact h.matched hc hb hq hs _ _
  unfold representative
  cases e : p.2.1.1.filter test with
  | nil =>
    refine ⟨D.p j,?_,fun hx hn => ?_⟩
    · rw [List.headD_nil,h.left]
    have nz : (pins D.raw S).mkQ (D.mark j) ≠ 0 :=
      fun z => hn ((Submodule.Quotient.mk_eq_zero _).mp z)
    obtain ⟨i,hi⟩ := exposed_of_selection D.raw D.p D.v x S sel (Sum.inr j) hx nz
    have mem : row i ∈ p.2.1.1.filter test :=
      List.mem_filter.mpr ⟨h.rows.mem_iff.mpr (List.mem_map.mpr ⟨i,by simp,rfl⟩),
        (hm _).mpr ((Submodule.Quotient.eq _).mp hi)⟩
    rw [e] at mem
    exact (List.not_mem_nil mem).elim
  | cons a R =>
    have ha : a ∈ p.2.1.1.filter test := by rw [e]; exact List.mem_cons_self
    obtain ⟨ha,ht⟩ := List.mem_filter.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (h.rows.mem_iff.mp ha)
    refine ⟨i,?_,fun _ _ => (hm _).mp ht⟩
    rw [List.headD_cons]

theorem represented_marks (sel : Parity.Selection D.raw D.p D.v x S) :
    ∃ o : J → I, (∀ j, representative p P (own j) = (row (o j)).1) ∧
      Representatives D.raw S (augmented D.raw D.p D.v) x (Sum.elim id o) := by
  choose o e ho using h.representative_row hc hb hq hs sel
  refine ⟨o,e,?_⟩
  rintro (i|j) hx hn
  · change D.raw i - D.raw i ∈ _
    rw [sub_self]; exact Submodule.zero_mem _
  exact ho j hx hn

include hx
omit hc hb hq hs in
theorem eval_off (i : I) : eval p.1.1 v (row i).2.1 = false ↔ x (D.raw i) = 0 := by
  rw [← Bool.not_eq_true,hx]
  rcases binary (x (D.raw i)) with eq|eq <;> simp [eq]

include ho
theorem promise_eq (i : I) (j : J) :
    (promised p v P (row i) (own j) : ℝ) = if o j = i then
      quotientWeights D.raw S D.mark x r j else 0 := by
  have ha : D.Below D.n (D.mark j) := below_sum (hb _) (hb _)
  simp only [promised,ho,beq_iff_eq,h.unique.eq_iff,h.markWord_eq hb,h.divides_iff hc hb hq hs ha,
    Bool.not_eq_true',h.inactive hx,quotientWeights,maskedWeight]
  split_ifs <;> simp only [Rat.cast_zero,h.mark]

theorem ledger_eq (i : I) :
    (ledger p v P (row i) : ℝ) = collect (Sum.elim id o)
      (quotientWeights D.raw S (augmented D.raw D.p D.v) x (Sum.elim w r)) i := by
  have collapse : divides p.1.1 (lanes p P) (row i).2.1 = true ↔ D.raw i ∈ pins D.raw S := by
    rw [h.form]; exact h.divides_iff hc hb hq hs (hb _)
  rw [ledger,Rat.cast_add,(h.owners.map (promised p v P (row i))).sum_eq,Finset.sum_map_toList]
  push_cast
  simp only [collapse,Bool.not_eq_true',h.eval_off hx,collect,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,id_eq,
    h.promise_eq hc hb hq hs hx ho]
  congr 1
  rw [sum_eq_single i]
  · erw [if_pos rfl]
    change _ = quotientWeights D.raw S D.raw x w i
    unfold quotientWeights maskedWeight
    split_ifs <;> simp only [h.weight,Rat.cast_zero]
  · intro k _ hki
    exact if_neg hki
  simp

theorem charged_eq (i : I) :
    (charged p v P (row i) : ℝ) = pinnedWeights S (collect (Sum.elim id o)
      (quotientWeights D.raw S (augmented D.raw D.p D.v) x (Sum.elim w r))) i := by
  have mag (j : I) : (magnitude (ledger p v P (row j)) : ℝ) = |(ledger p v P (row j):ℝ)| := by
    unfold magnitude
    split
    · next h => rw [abs_of_neg (by exact_mod_cast h)]; push_cast; ring
    next h => rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]
  rw [charged,pinnedWeights,Rat.cast_sub,h.ledger_eq hc hb hq hs hx ho]
  simp only [List.contains_iff_mem,hq]
  split
  · rw [penalty,pinCost,(h.rows.map (fun i => magnitude (ledger p v P i))).sum_eq,
      Finset.sum_map_toList]
    push_cast
    simp only [mag,h.ledger_eq hc hb hq hs hx ho]
  simp

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.charged_eq
#print axioms Reservations.Paper.Fair.Search.Reads.represented_marks



