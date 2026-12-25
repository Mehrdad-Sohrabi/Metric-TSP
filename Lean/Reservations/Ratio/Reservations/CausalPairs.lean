import Reservations.SiteClasses

/-!
# A causal choice of the kept pair links

`RecursiveTSP.Pricing.choose_pairs` proves that kept links making every ordinary test odd
exist, and `Connectors.Family.K` takes one of them by `Classical.choose` over the whole core.
The proof of `choose_pairs` actually builds the choice downwards: the link kept at removal
`i` is decided by the parity of its test in the core together with the links kept at later
removals, since earlier links never cross a later test.

`causalPairs G a b U` is that construction as a function (`causalPairs_eq`). It satisfies the
conclusion of `choose_pairs` (`causalPairs_swapped`, `causalPairs_odd`), and it is local
(`causalPairs_congr`): the links kept from removal `i` on depend only on the parities of the
core at the tests of removals `i, i+1, …`. These are the paper's "fixed ties": a change of
the core away from those tests leaves the kept links from `i` on unchanged.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m : ℕ}

theorem crossings_add' (S : Finset (Fin n)) (M N : Edges n) :
    crossings S (M + N) = crossings S M + crossings S N := by
  simp only [crossings,Multiset.filter_add,Multiset.card_add]

theorem crossings_cons' (S : Finset (Fin n)) (F : Edges n) (e : Label n) :
    crossings S (e ::ₘ F) = (if e ∈ cutEdges S then 1 else 0) + crossings S F := by
  simp only [crossings,Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- The kept links, decided downwards from the last removal. -/
def causalPairs (G : Edges n) (a b : Fin m → Label n) (U : Fin m → Finset (Fin n))
    (i : Fin m) : Label n :=
  if Odd (crossings (U i) (G + ((univ.filter fun j : Fin m => i < j).attach.val.map
      fun j => causalPairs G a b U j.1)))
  then b i else a i
termination_by m - i.val
decreasing_by
  have := (mem_filter.mp j.2).2
  have _h1 : (i:ℕ) < j.1 := this
  have _h2 := j.1.isLt
  omega

variable (G : Edges n) (a b : Fin m → Label n) (U : Fin m → Finset (Fin n))

theorem causalPairs_eq (i : Fin m) :
    causalPairs G a b U i =
      if Odd (crossings (U i) (G + copies (univ.filter fun j : Fin m => i < j) (causalPairs G a b U)))
      then b i else a i := by
  have key : ∀ (t : Finset (Fin m)) (f : Fin m → Label n),
      (t.attach.val.map fun j => f j.1) = t.val.map f := by
    intro t f
    rw [Finset.attach_val]
    exact Multiset.attach_map_val' t.val f
  rw [causalPairs]
  unfold copies
  rw [key]

theorem causalPairs_mem (i : Fin m) : causalPairs G a b U i = a i ∨ causalPairs G a b U i = b i := by
  rw [causalPairs_eq]
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- The reserved link: the other link of the pair. -/
def causalReserved (i : Fin m) : Label n :=
  if causalPairs G a b U i = a i then b i else a i

theorem causalPairs_swapped (hne : ∀ i, a i ≠ b i) :
    ∀ i, (causalPairs G a b U i = a i ∧ causalReserved G a b U i = b i) ∨
      (causalPairs G a b U i = b i ∧ causalReserved G a b U i = a i) := by
  intro i
  unfold causalReserved
  rcases causalPairs_mem G a b U i with h|h
  · exact .inl ⟨h,by rw [if_pos h]⟩
  · exact .inr ⟨h,by rw [if_neg (by rw [h]; exact (hne i).symm)]⟩

/-- Crossings of a copied family, link by link. -/
theorem crossings_copies {ι : Type*} (X : Finset (Fin n)) (s : Finset ι) (f : ι → Label n) :
    crossings X (copies s f) = ∑ j ∈ s, if f j ∈ cutEdges X then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies,crossings]
  | insert j s hj ih =>
    simp only [copies] at ih ⊢
    rw [insert_val_of_notMem hj,Multiset.map_cons,crossings_cons',ih,sum_insert hj]

theorem sum_split_at {M : Type*} [AddCommMonoid M] (i : Fin m) (f : Fin m → M) :
    ∑ j, f j = (∑ j ∈ univ.filter (fun j => j < i), f j) +
      (f i + ∑ j ∈ univ.filter (fun j => i < j), f j) := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => j < i)]
  congr 1
  have h : univ.filter (fun j => ¬ j < i) = insert i (univ.filter (fun j => i < j)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,not_lt]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with h|h
      · exact .inl h.symm
      · exact .inr h
    · rintro (rfl|h)
      · exact le_rfl
      · exact h.le
  rw [h,sum_insert (by simp)]

/-- **The ordinary tests are odd** with the causal choice. -/
theorem causalPairs_odd (ha : ∀ i, a i ∈ cutEdges (U i)) (hb : ∀ i, b i ∉ cutEdges (U i))
    (horder : ∀ i j, i < j → a i ∉ cutEdges (U j) ∧ b i ∉ cutEdges (U j)) (i : Fin m) :
    Odd (crossings (U i) (G + copies univ (causalPairs G a b U))) := by
  set K := causalPairs G a b U with hK
  let f : Fin m → ℕ := fun j => if K j ∈ cutEdges (U i) then 1 else 0
  have hlow : ∑ j ∈ univ.filter (fun j => j < i), f j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hji := (mem_filter.mp hj).2
    rcases causalPairs_mem G a b U j with h|h
    · change (if K j ∈ cutEdges (U i) then 1 else 0) = 0
      rw [show K j = a j from h,if_neg (horder j i hji).1]
    · change (if K j ∈ cutEdges (U i) then 1 else 0) = 0
      rw [show K j = b j from h,if_neg (horder j i hji).2]
  have htot : crossings (U i) (G + copies univ K) =
      crossings (U i) G + (f i + ∑ j ∈ univ.filter (fun j => i < j), f j) := by
    rw [crossings_add',crossings_copies,sum_split_at i f,hlow,zero_add]
  have hdef := causalPairs_eq G a b U i
  rw [crossings_add',crossings_copies] at hdef
  change K i = if Odd (crossings (U i) G + ∑ j ∈ univ.filter (fun j => i < j), f j)
    then b i else a i at hdef
  rw [htot]
  by_cases hodd : Odd (crossings (U i) G + ∑ j ∈ univ.filter (fun j => i < j), f j)
  · rw [if_pos hodd] at hdef
    have fi : f i = 0 := by
      change (if K i ∈ cutEdges (U i) then 1 else 0) = 0
      rw [hdef,if_neg (hb i)]
    rw [fi,zero_add]
    exact hodd
  · rw [if_neg hodd] at hdef
    have fi : f i = 1 := by
      change (if K i ∈ cutEdges (U i) then 1 else 0) = 1
      rw [hdef,if_pos (ha i)]
    rw [fi]
    have e : crossings (U i) G + (1 + ∑ j ∈ univ.filter (fun j => i < j), f j) =
        (crossings (U i) G + ∑ j ∈ univ.filter (fun j => i < j), f j) + 1 := by ring
    rw [e]
    exact (Nat.not_odd_iff_even.mp hodd).add_one

/-- **Fixed ties.** The links kept from removal `i` on depend only on the parities of the core
at the tests of the removals from `i` on. -/
theorem causalPairs_congr (G G' : Edges n) (i : Fin m)
    (hG : ∀ j : Fin m, i ≤ j → crossings (U j) G % 2 = crossings (U j) G' % 2) :
    ∀ j : Fin m, i ≤ j → causalPairs G a b U j = causalPairs G' a b U j := by
  intro j hj
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    rw [causalPairs_eq G,causalPairs_eq G']
    have hrest : copies (univ.filter fun l : Fin m => j < l) (causalPairs G a b U) =
        copies (univ.filter fun l : Fin m => j < l) (causalPairs G' a b U) := by
      unfold copies
      refine Multiset.map_congr rfl fun l hl => ?_
      have hl' := (mem_filter.mp (mem_val.mp hl)).2
      exact ih l hl' (hj.trans hl'.le)
    rw [hrest,crossings_add',crossings_add']
    have hp := hG j hj
    have hAB : Odd (crossings (U j) G) ↔ Odd (crossings (U j) G') := by
      rw [Nat.odd_iff,Nat.odd_iff,hp]
    have : Odd (crossings (U j) G + crossings (U j) (copies (univ.filter fun l : Fin m => j < l)
        (causalPairs G' a b U))) ↔ Odd (crossings (U j) G' + crossings (U j)
        (copies (univ.filter fun l : Fin m => j < l) (causalPairs G' a b U))) := by
      rw [Nat.odd_add,Nat.odd_add,hAB]
    simp only [this]

end Reservations.Incidence.Plan
