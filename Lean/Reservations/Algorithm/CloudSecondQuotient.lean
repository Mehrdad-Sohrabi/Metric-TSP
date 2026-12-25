import CloudSecondLedger
import CloudCoverFairTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two masks delivered by the signed join, first for any lawful selection and
then for the pass testing all rows. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

def vote (p : Book) (v P picked : Bits) (r : Row) : Bool :=
  if p.2.2.any (fun a => a.2.1 == r.1) then
    p.2.2.any (fun a => (a.2.1 == r.1) && picked.contains a.1.1)
  else decide (0 < charged p v P r)

def quote (p : Book) (v P picked : Bits) (mix : Bool) : Bits :=
  (p.2.1.1.filter fun r => vote p v P picked r ^^ (mix && eval p.1.1 v r.2.1)).map Prod.fst

def quotientPair (solve : JoinSolver) (p : Book) (v P : Bits) : Rows :=
  let z := select solve (p.1.2,priced p v P)
  [quote p v P z false,quote p v P z true]

def clearTrials (solve : JoinSolver) (p : Book) (v d : Bits) :=
  quotientPair solve p v (clearRun p v d p.1.1)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
section
variable (h : Reads p D e B edge w r row own)
include h

theorem q_represented (v P z : Bits) (y : Mask A)
    (he : ∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked z)
    (hf : ∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < charged p v P (row i))) (i : I) :
    vote p v P z (row i) = true ↔ y (D.raw i) = 1 := by
  simp only [vote, List.any_eq_true, h.links.mem_iff, List.mem_map, mem_toList, mem_univ,
    true_and, beq_iff_eq]
  by_cases hi : ∃ a, edge a = i
  · obtain ⟨a,rfl⟩ := hi
    have found : ∃ x, (∃ a, (((B.pos a).val,((B.box (B.src a)).val,
        (B.box (B.dst a)).val)),row (edge a)) = x) ∧ x.2.1 = (row (edge a)).1 :=
      ⟨_,⟨a,rfl⟩,rfl⟩
    rw [ite_eq_left found,he,Layout.picked,mem_filter]
    simp only [List.any_eq_true,h.links.mem_iff,List.mem_map,mem_toList,mem_univ,true_and,
      Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨b,rfl⟩,eq,inZ⟩
      have ab : b = a := edge.injective (h.unique eq)
      subst b; exact inZ
    exact fun hz => ⟨_,⟨a,rfl⟩,rfl,hz⟩
  rw [hf _ (not_exists.mp hi)]
  split
  · next hx =>
      obtain ⟨_,⟨a,rfl⟩,eq⟩ := hx
      exact (hi ⟨a,h.unique eq⟩).elim
  simp

theorem q_recorded {v : Bits} {x : Mask A} (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1) (P z : Bits) (y : Mask A)
    (he : ∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked z)
    (hf : ∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < charged p v P (row i))) (b : Bool) (i : I) :
    (row i).1 ∈ quote p v P z b ↔
      (if b then x + y else y) (D.raw i) = 1 := by
  rw [quote,List.mem_map]
  have hm : (∃ a ∈ p.2.1.1.filter (fun r =>
      vote p v P z r ^^ (b && eval p.1.1 v r.2.1)), a.1 = (row i).1) ↔
      (vote p v P z (row i) ^^ (b && eval p.1.1 v (row i).2.1)) = true := by
    simp only [List.mem_filter,h.rows.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨⟨j,rfl⟩,hj⟩,eq⟩
      obtain rfl := h.unique eq
      exact hj
    exact fun hv => ⟨_,⟨⟨i,rfl⟩,hv⟩,rfl⟩
  rw [hm]
  have hu := h.q_represented v P z y he hf i
  cases b
  · simpa using hu
  have hh := hx i
  simp only [ite_true,LinearMap.add_apply,Bool.true_and]
  rcases binary (y (D.raw i)) with hy|hy <;> rcases binary (x (D.raw i)) with ht|ht <;>
    cases q : vote p v P z (row i) <;> cases u : eval p.1.1 v (row i).2.1 <;>
      simp [q,u,hy,ht,double_zero] at hu hh ⊢

end
variable {S : Finset I} {P v d : Bits} {x : Mask A} {s : J → Bool} {solve : JoinSolver}
    {u : I → ℝ} {t m₀ : J → ℝ}

theorem evaluation_sum (f : A → ℝ) :
    (∑ a, Sum.elim (D.ordinary u r t) m₀ a * f (augmented D.raw D.p D.v a)) =
      D.evaluation u r t m₀ f := by
  simp only [evaluation,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr,
    System.ordinary,add_mul,sum_add_distrib,collect_sum]
  simp only [System.value,slot,↓reduceIte,Bool.false_eq_true,System.mark]
  ring

theorem quotientPair_spec (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (hq : ∀ i, (row i).1 ∈ P ↔ i ∈ S) (sep : Separated D S)
    (sel : Parity.Selection D.raw D.p D.v x S) :
    ∃ z ∈ quotientPair solve p v P, ∃ y : Mask A, Encoded D row z y ∧
      D.evaluation u r t m₀ (selectionPrice (pins D.raw S) x) ≤ D.val u r t m₀ y := by
  obtain ⟨o,ho,hr⟩ := h.represented_marks hc hb hq sep sel
  obtain ⟨y,he,hf,_,hp⟩ := Layout.select_quotient hs (h.priced_items v P) hg hr
    (Sum.elim (D.ordinary u r t) m₀) (h.charged_eq hc hb hq sep hx ho)
  have award : D.evaluation u r t m₀ (selectionPrice (pins D.raw S) x) ≤
      (D.val u r t m₀ y + D.val u r t m₀ (x+y))/2 := by
    simp only [System.val,← evaluation_sum,selection_price_eq]
    exact hp
  let L := select solve (n,priced p v P)
  have hz (b : Bool) : quote p v P L b ∈ quotientPair solve p v P := by
    cases b <;> simp only [quotientPair,h.size,L,List.mem_cons,true_or,or_true]
  by_cases yes : D.evaluation u r t m₀ (selectionPrice (pins D.raw S) x) ≤ D.val u r t m₀ y
  · exact ⟨_,hz false,y,h.q_recorded hx P L y he hf false,yes⟩
  exact ⟨_,hz true,x+y,h.q_recorded hx P L y he hf true,by linarith only [award,yes]⟩

theorem clearTrials_spec (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (hsd : ∀ j, d.contains (own j).1.1 = s j) :
    ∃ z ∈ clearTrials solve p v d, ∃ y : Mask A, Encoded D row z y ∧
      D.evaluation u r t m₀ (selectionPrice (D.L x s D.n) x) ≤ D.val u r t m₀ y :=
  h.quotientPair_spec hs hg hc hb hx (h.clearRun_final hc hb hx hsd) (separated_run D x s _)
    (D.final_selection x s)

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.clearTrials_spec
