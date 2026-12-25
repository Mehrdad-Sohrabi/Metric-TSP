import Reservations.SpokeAdvanceMarker
/-! Only a new path avoiding all previous edges can add a block.
Each other successful insertion is charged once, not twice. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open Finset Classical
set_option maxHeartbeats 730000
variable {ι α β : Type*} [LinearOrder ι] [DecidableEq α]
  {S : Finset ι} {path : ι → Finset α} {side : ι → α → β}


def Exclusive (path : ι → Finset α) (s : Finset ι) (i : ι) : Prop :=
  ∀ e ∈ path i, ∀ j ∈ s, j < i → e ∉ path j

def units (path : ι → Finset α) (s : Finset ι) (i : ι) : ℕ :=
  if Exclusive path s i then 2 else 1

theorem class_count (C : Colors S path side) (s : Finset ι) (hs : s ⊆ S) :
    ∃ A : Finset ι, ∃ blocks : Finset (Finset α),
      A ⊆ s ∧ (∀ i ∈ A, Adds path s i) ∧
      (∀ i ∈ s, ∀ e ∈ path i, ∃ K ∈ blocks, e ∈ K) ∧
      (∀ j ∈ S, (∀ i ∈ s, i < j) → ∀ K ∈ blocks, Mono side j K) ∧
      blocks.card + s.card ≤ ∑ j ∈ A, units path s j := by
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
    have before : (∑ j ∈ A, units path (insert i s) j) = ∑ j ∈ A, units path s j := by
      refine sum_congr rfl fun j hj => ?_
      unfold units
      have eq : Exclusive path (insert i s) j ↔ Exclusive path s j := by
        refine ⟨fun h e he k hk => h e he k (mem_insert_of_mem hk),?_⟩
        intro h e he k hk lt
        rcases mem_insert.mp hk with rfl|hk
        · exact (lt_asymm lt (order j (inA hj))).elim
        exact h _ he k hk lt
      simp only [eq]
    by_cases fresh : Adds path (insert i s) i
    · have hn : i ∉ A := fun h => off (inA h)
      have addsNew : ∀ k ∈ insert i A, Adds path (insert i s) k := by
        intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact fresh
        exact old k hk
      by_cases solo : Exclusive path (insert i s) i
      · refine ⟨insert i A,insert (path i) B,insert_subset_insert i inA,addsNew,?_,?_,?_⟩
        · intro k hk e he
          rcases mem_insert.mp hk with rfl|hk
          · exact ⟨_,mem_insert_self ..,he⟩
          obtain ⟨K,hK,h⟩ := cover k hk e he
          exact ⟨K,mem_insert_of_mem hK,h⟩
        · intro j hj lt K hK
          rcases mem_insert.mp hK with rfl|hK
          · exact C.constant j hj i hi (lt _ (mem_insert_self ..))
          exact flat j hj (fun k hk => lt k (mem_insert_of_mem hk)) K hK
        have le := card_insert_le (path i) B
        rw [card_insert_of_notMem off,sum_insert hn,before,units,if_pos solo]
        omega
      unfold Exclusive at solo
      push Not at solo
      obtain ⟨e,he,j,hj,lt,other⟩ := solo
      obtain ⟨K,hK,hit⟩ := cover j ((mem_insert.mp hj).resolve_left lt.ne) e other
      refine ⟨insert i A,insert (path i ∪ K) (B.erase K),insert_subset_insert i inA,addsNew,?_,?_,?_⟩
      · intro k hk f hf
        rcases mem_insert.mp hk with rfl|hk
        · exact ⟨_,mem_insert_self ..,mem_union_left _ hf⟩
        obtain ⟨J,hJ,h⟩ := cover k hk f hf
        by_cases eq : J = K
        · exact ⟨_,mem_insert_self ..,mem_union_right _ (eq ▸ h)⟩
        exact ⟨_,mem_insert_of_mem (mem_erase.mpr ⟨eq,hJ⟩),h⟩
      · intro k hk late J hJ
        have previous := flat k hk (fun j hj => late j (mem_insert_of_mem hj))
        rcases mem_insert.mp hJ with rfl|hJ
        · exact glue (C.constant k hk i hi (late _ (mem_insert_self ..))) (previous K hK)
            he hit rfl
        exact previous J (mem_of_mem_erase hJ)
      have le := card_insert_le (path i ∪ K) (B.erase K)
      have drop := card_erase_lt_of_mem hK
      have ge : 1 ≤ units path (insert i s) i := by unfold units; split <;> decide
      rw [card_insert_of_notMem off,sum_insert hn,before]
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
    rw [card_insert_of_notMem off,before]
    omega


theorem refined (C : Colors S path side) :
    ∃ A ⊆ S, (∀ i ∈ A, Adds path S i) ∧ S.card ≤ ∑ i ∈ A, units path S i := by
  obtain ⟨A,B,sub,add,_,_,le⟩ := class_count C S (Subset.refl _)
  exact ⟨A,sub,add,by omega⟩

end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.refined
