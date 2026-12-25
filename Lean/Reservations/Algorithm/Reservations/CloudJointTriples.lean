import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Push

/-! A vertex proof of the exceptional-contact bound in §12.5.
Choose the last triangle inserted. Each earlier triangle stays on one
side of the separating vertex. Induct on these two families, copying
only the separating vertex. This saves one more than the component
count required in the manuscript. -/
namespace Reservations.Manuscript.Sparse
open Classical Finset

variable {ι α : Type*} [LinearOrder ι] {S : Finset ι} {V : Finset α}
  {parts : ι → Finset α}

def Divides (S : Finset ι) (parts : ι → Finset α) : Prop :=
  ∀ i ∈ S, ∃ z ∈ parts i, ∃ f : α → Prop,
    (∃ a ∈ parts i, a ≠ z ∧ f a) ∧ (∃ b ∈ parts i, b ≠ z ∧ ¬f b) ∧
    ∀ j ∈ S, j < i → ∀ a ∈ parts j, a ≠ z → ∀ b ∈ parts j, b ≠ z → (f a ↔ f b)

theorem Divides.sub (C : Divides S parts) {A : Finset ι} (h : A ⊆ S) :
    Divides A parts := by
  intro i hi
  obtain ⟨z,hz,f,a,b,rest⟩ := C i (h hi)
  exact ⟨z,hz,f,a,b,fun j hj => rest j (h hj)⟩

private theorem pair_size {a b : α} (h : a ≠ b) (ha : a ∈ V) (hb : b ∈ V) :
    2 ≤ V.card := by
  have sub : ({a,b} : Finset α) ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
  simpa [h] using card_le_card sub

theorem divide_count (C : Divides S parts) (sub : ∀ i ∈ S, parts i ⊆ V)
    (size : 2 ≤ V.card) : S.card + 2 ≤ V.card := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simpa using size
    let i := S.max' ne
    have hi : i ∈ S := S.max'_mem ne
    obtain ⟨z,hz,f,⟨a,ha,na,fa⟩,⟨b,hb,nb,fb⟩,prior⟩ := C i hi
    have mem := sub i hi
    let A := V.filter fun x => x = z ∨ f x
    let B := V.filter fun x => x = z ∨ ¬f x
    have sa : 2 ≤ A.card := pair_size na
      (mem_filter.mpr ⟨mem ha,.inr fa⟩) (mem_filter.mpr ⟨mem hz,.inl rfl⟩)
    have sb : 2 ≤ B.card := pair_size nb
      (mem_filter.mpr ⟨mem hb,.inr fb⟩) (mem_filter.mpr ⟨mem hz,.inl rfl⟩)
    have both : A ∪ B = V := by
      ext x
      simp only [A,B,mem_union,mem_filter]
      by_cases h : f x <;> simp [h] <;> exact fun t _ => t
    have cross : A ∩ B = {z} := by
      ext x
      simp only [A,B,mem_inter,mem_filter,mem_singleton]
      by_cases h : x = z
      · simp [h,mem hz]
      simp [h]
      exact fun _ t _ => t
    have count := card_union_add_card_inter A B
    rw [both,cross,card_singleton] at count
    let left := fun j => parts j ⊆ A
    have pred : S.erase i ⊂ S := erase_ssubset hi
    have lower := ih _ (Finset.ssubset_of_subset_of_ssubset (filter_subset left _) pred)
      (C.sub ((filter_subset _ _).trans pred.1)) (fun _ hj => (mem_filter.mp hj).2) sa
    have right (j) (hj : j ∈ (S.erase i).filter fun j => ¬left j) : parts j ⊆ B := by
      obtain ⟨h,off⟩ := mem_filter.mp hj
      obtain ⟨neq,hj⟩ := mem_erase.mp h
      have earlier : j < i := lt_of_le_of_ne (le_max' S j hj) neq
      obtain ⟨x,hx,out⟩ := not_subset.mp off
      have no : ¬ (x = z ∨ f x) := fun hit => out (mem_filter.mpr ⟨sub j hj hx,hit⟩)
      obtain ⟨away,other⟩ := not_or.mp no
      intro y hy
      refine mem_filter.mpr ⟨sub j hj hy,?_⟩
      by_cases hit : y = z
      · exact .inl hit
      exact .inr (fun h => other ((prior j hj earlier y hy hit x hx away).mp h))
    have upper := ih _ (Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) pred)
      (C.sub ((filter_subset _ _).trans pred.1)) right sb
    have eq := card_filter_add_card_filter_not (s:=S.erase i) left
    have rem := card_erase_add_one hi
    omega

theorem exceptional_count (C : Divides S parts) (sub : ∀ i ∈ S, parts i ⊆ V)
    (ne : S.Nonempty) : S.card + 2 ≤ V.card := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨z,hz,f,⟨a,ha,h,_⟩,_⟩ := C i hi
  exact divide_count C sub (pair_size h (sub i hi ha) (sub i hi hz))

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.exceptional_count
