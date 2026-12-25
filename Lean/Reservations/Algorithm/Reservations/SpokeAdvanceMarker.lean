import Reservations.Heights
/-!
An edge version of the third-contact count in §12.5. The third piece
of site i gives a two-coloring of all path edges. Its own path has edges
of both colors. Each preceding path in insertion order has only one
color, since it cannot bypass the mandatory contact.

Keep a family of edge sets, each monochromatic for every unprocessed
site. An insertion that adds an unused edge contributes at most one
set. Otherwise the two colors identify two distinct sets, which can
be coalesced. The family need not be a partition.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open Finset Classical
set_option maxHeartbeats 730000
variable {ι α β : Type*} [LinearOrder ι] [DecidableEq α]
  {S : Finset ι} {path : ι → Finset α} {side : ι → α → β}


structure Colors (S : Finset ι) (path : ι → Finset α) (side : ι → α → β) : Prop where
  both : ∀ i ∈ S, ∃ e ∈ path i, ∃ f ∈ path i, side i e ≠ side i f
  constant : ∀ i ∈ S, ∀ j ∈ S, j < i →
    ∀ e ∈ path j, ∀ f ∈ path j, side i e = side i f

def Adds (path : ι → Finset α) (s : Finset ι) (i : ι) : Prop :=
  ∃ e ∈ path i, ∀ j ∈ s, j < i → e ∉ path j

def Mono (side : ι → α → β) (i : ι) (K : Finset α) : Prop :=
  ∀ e ∈ K, ∀ f ∈ K, side i e = side i f

theorem glue {i : ι} {A B : Finset α} {e f : α} (a : Mono side i A) (b : Mono side i B)
    (he : e ∈ A) (hf : f ∈ B) (eq : side i e = side i f) : Mono side i (A ∪ B) := by
  have mid (x : α) (hx : x ∈ A ∪ B) : side i x = side i f := by
    rcases mem_union.mp hx with ha|hb
    · exact (a x ha e he).trans eq
    exact b x hb f hf
  exact fun x hx y hy => (mid x hx).trans (mid y hy).symm

theorem certificate (C : Colors S path side) (s : Finset ι) (hs : s ⊆ S) :
    ∃ A : Finset ι, ∃ blocks : Finset (Finset α),
      A ⊆ s ∧ (∀ i ∈ A, Adds path s i) ∧
      (∀ i ∈ s, ∀ e ∈ path i, ∃ K ∈ blocks, e ∈ K) ∧
      (∀ j ∈ S, (∀ i ∈ s, i < j) → ∀ K ∈ blocks, Mono side j K) ∧
      blocks.card + s.card ≤ 2 * A.card := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅,∅,by simp⟩
  | insert i s order ih =>
    have off : i ∉ s := fun h => (lt_irrefl i) (order i h)
    have hi := hs (mem_insert_self i s)
    have sub : s ⊆ S := (subset_insert ..).trans hs
    obtain ⟨A,B,inA,adds,cover,flat,count⟩ := ih sub
    have old : ∀ j ∈ A, Adds path (insert i s) j := by
      intro j hj
      obtain ⟨e,he,h⟩ := adds j hj
      refine ⟨e,he,?_⟩
      intro k hk lt
      rcases mem_insert.mp hk with rfl|hk
      · exact (lt_asymm lt (order j (inA hj))).elim
      exact h k hk lt
    by_cases fresh : Adds path (insert i s) i
    · refine ⟨insert i A,insert (path i) B,insert_subset_insert i inA,?_,?_,?_,?_⟩
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact fresh
        exact old k hk
      · intro k hk e he
        rcases mem_insert.mp hk with rfl|hk
        · exact ⟨_,mem_insert_self ..,he⟩
        obtain ⟨K,hK,h⟩ := cover k hk e he
        exact ⟨K,mem_insert_of_mem hK,h⟩
      · intro j hj lt K hK
        rcases mem_insert.mp hK with rfl|hK
        · exact C.constant j hj i hi (lt _ (mem_insert_self ..))
        exact flat j hj (fun k hk => lt k (mem_insert_of_mem hk)) K hK
      have hn : i ∉ A := fun h => off (inA h)
      have le := card_insert_le (path i) B
      rw [card_insert_of_notMem off,card_insert_of_notMem hn]
      omega
    have used : ∀ e ∈ path i, ∃ K ∈ B, e ∈ K := by
      intro e he
      by_contra none
      refine fresh ⟨e,he,?_⟩
      intro j hj lt he'
      exact none (cover j ((mem_insert.mp hj).resolve_left lt.ne) e he')
    obtain ⟨e,he,f,hf,diff⟩ := C.both i hi
    obtain ⟨X,hX,ex⟩ := used e he
    obtain ⟨Y,hY,fy⟩ := used f hf
    have ne : Y ≠ X := by
      intro eq
      exact diff (flat i hi order X hX e ex f (eq ▸ fy))
    let B' := insert (X ∪ Y) ((B.erase X).erase Y)
    have move (a : α) (ha : ∃ K ∈ B, a ∈ K) : ∃ K ∈ B', a ∈ K := by
      obtain ⟨K,hK,ak⟩ := ha
      by_cases x : K = X
      · exact ⟨_,mem_insert_self ..,mem_union_left _ (x ▸ ak)⟩
      by_cases y : K = Y
      · exact ⟨_,mem_insert_self ..,mem_union_right _ (y ▸ ak)⟩
      exact ⟨K,mem_insert_of_mem (mem_erase.mpr ⟨y,mem_erase.mpr ⟨x,hK⟩⟩),ak⟩
    refine ⟨A,B',inA.trans (subset_insert ..),old,?_,?_,?_⟩
    · intro j hj a ha
      apply move
      rcases mem_insert.mp hj with rfl|hj
      · exact used a ha
      exact cover j hj a ha
    · intro j hj lt K hK
      have same := flat j hj (fun k hk => lt k (mem_insert_of_mem hk))
      rcases mem_insert.mp hK with rfl|hK
      · exact glue (same X hX) (same Y hY) ex fy
          (C.constant j hj i hi (lt _ (mem_insert_self ..)) e he f hf)
      exact same K (mem_erase.mp (mem_erase.mp hK).2).2
    have dropX := card_erase_lt_of_mem hX
    have dropY := card_erase_lt_of_mem (show Y ∈ B.erase X from mem_erase.mpr ⟨ne,hY⟩)
    have join : B'.card ≤ ((B.erase X).erase Y).card + 1 := card_insert_le _ _
    rw [card_insert_of_notMem off]
    omega

theorem half (C : Colors S path side) :
    ∃ A ⊆ S, (∀ i ∈ A, Adds path S i) ∧ S.card ≤ 2*A.card := by
  obtain ⟨A,B,sub,add,_,_,le⟩ := certificate C S (Subset.refl _)
  exact ⟨A,sub,add,by omega⟩

end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.half
