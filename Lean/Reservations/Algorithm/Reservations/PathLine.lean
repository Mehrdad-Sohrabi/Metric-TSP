import Reservations.PathSelection

/-!
# From selected tests to the actual path edge deletions
A path edge is indexed by its lower position. The full labeled graph
contains the fixed edges and one copy at each path position. Witness
selection then determines the entire kept graph and all successor
reservations, including multiplicities.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1600000

variable {P : Problem} {L : Layout P} {n : ℕ} {i j p : ℕ} {A : Finset ℕ}

theorem copies_decomposition {E : Finset ℕ} {f : ℕ → ℕ} (lab : ℕ → Label n)
    (h : Set.InjOn f A) (hs : A.image f ⊆ E) :
    copies E lab = copies (E \ A.image f) lab + copies A (lab ∘ f) := by
  have hle : (A.image f).val ≤ E.val := (Multiset.le_iff_subset (A.image f).nodup).mpr hs
  have hh : copies A (lab ∘ f) = copies (A.image f) lab := by
    rw [copies,copies,image_val_of_injOn h,Multiset.map_map]
  rw [hh,copies,copies,copies,← Multiset.map_add,sdiff_val,tsub_add_cancel_of_le hle]

theorem flip_link {U V : Piece n} {e : Label n} (h : Links U V e) : Links V U e := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨v,hv,u,hu,Sym2.eq_swap⟩

namespace Layout
variable (L)

def slot (i : ℕ) := min i (L.next i)
def back (i : ℕ) := if i+1 = L.next i then i-1 else i+1
def prev (i : ℕ) := min i (L.back i)

theorem step (hi : i ∈ P.vertices) : i+1 = L.next i ∨ L.next i+1 = i :=
  (L.points _ hi _ (L.adjacent i hi)).imp And.left And.left

theorem pred_step (hi : i ∈ P.vertices) (hp : 0 < i) :
    i+1 = L.back i ∨ L.back i+1 = i := by
  have h := L.step hi
  unfold back
  split <;> omega

theorem different (hi : i ∈ P.vertices) (hp : 0 < i) : L.slot i ≠ L.prev i := by
  have h := L.step hi
  unfold slot prev back
  split <;> omega

theorem slot_inj (h : P.stable A) : Set.InjOn L.slot A := by
  intro i hi j hj he
  have h₁ := L.step (h.1 hi)
  have h₂ := L.step (h.1 hj)
  by_contra hn
  have h₃ := L.separated h hi hj hn
  unfold length slot at *
  omega

theorem prev_inj (h : P.stable A) (hp : ∀ i ∈ P.vertices, 0 < i) : Set.InjOn L.prev A := by
  intro i hi j hj he
  have h₁ := L.pred_step (h.1 hi) (hp i (h.1 hi))
  have h₂ := L.pred_step (h.1 hj) (hp j (h.1 hj))
  by_contra hn
  have h₃ := L.separated h hi hj hn
  unfold length prev at *
  omega

end Layout

/-- The line can be a disjoint union of position ranges. Its fixed
subgraph connects the contents of each child and includes all other
already determined attachments. -/
structure Line (L : Layout P) (n : ℕ) where
  cell : ℕ → Piece n
  fixed : Edges n
  positions : Finset ℕ
  label : ℕ → Label n
  pieces : ∀ p, Joined fixed (cell p)
  disjoint : ∀ a b, a ≠ b → Disjoint (cell a) (cell b)
  links : ∀ p ∈ positions, Links (cell p) (cell (p+1)) (label p)
  interior : ∀ i ∈ P.vertices, 0 < i ∧ i-1 ∈ positions ∧ i ∈ positions
  path : ∀ i ∈ P.vertices, ∀ j ∈ L.targets i, ∀ p, min i j ≤ p → p < max i j → p ∈ positions

namespace Line
variable (B : Line L n)

def whole := B.fixed + copies B.positions B.label
def keptPos (A : Finset ℕ) := B.positions \ A.image L.slot
def outside (A : Finset ℕ) := B.keptPos A \ A.image L.prev
def kept (A : Finset ℕ) := B.fixed + copies (B.keptPos A) B.label
def reserve := B.label ∘ L.slot
def predecessor := B.label ∘ L.prev

theorem slot_mem (hi : i ∈ P.vertices) : L.slot i ∈ B.positions := by
  obtain ⟨hp,hl,hr⟩ := B.interior _ hi
  have h := L.step hi
  rcases (show L.slot i = i-1 ∨ L.slot i = i by unfold Layout.slot; omega) with h|h
  · exact h.symm ▸ hl
  · exact h.symm ▸ hr

theorem prev_mem (hi : i ∈ P.vertices) : L.prev i ∈ B.positions := by
  obtain ⟨hp,hl,hr⟩ := B.interior _ hi
  have h := L.pred_step hi hp
  rcases (show L.prev i = i-1 ∨ L.prev i = i by unfold Layout.prev; omega) with h|h
  · exact h.symm ▸ hl
  · exact h.symm ▸ hr

theorem prev_kept (h : P.stable A) (hi : i ∈ A) : L.prev i ∈ B.keptPos A := by
  have hp := (B.interior i (h.1 hi)).1
  refine mem_sdiff.mpr ⟨B.prev_mem (h.1 hi),?_⟩
  intro he
  obtain ⟨j,hj,hh⟩ := mem_image.mp he
  by_cases h' : i = j
  · subst j; exact L.different (h.1 hi) hp hh
  have h₁ := L.step (h.1 hj)
  have h₂ := L.pred_step (h.1 hi) hp
  have h₃ := L.separated h hi hj h'
  unfold Layout.prev Layout.slot length at *
  omega

theorem reserve_split (h : P.stable A) :
    B.whole = B.kept A + copies A B.reserve := by
  have hs : A.image L.slot ⊆ B.positions := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact B.slot_mem (h.1 hi)
  rw [whole,copies_decomposition B.label (L.slot_inj h) hs,← add_assoc]
  rfl

theorem predecessor_split (h : P.stable A) :
    B.kept A = B.fixed + copies (B.outside A) B.label + copies A B.predecessor := by
  have hs : A.image L.prev ⊆ B.keptPos A := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact B.prev_kept h hi
  rw [kept,copies_decomposition B.label (L.prev_inj h (fun i hi => (B.interior i hi).1)) hs,← add_assoc]
  rfl

theorem neighbor {a b : ℕ} (h : a+1 = b ∨ b+1 = a) (hp : min a b ∈ B.positions) :
    Links (B.cell a) (B.cell b) (B.label (min a b)) := by
  have hl := B.links _ hp
  rcases h with h|h
  · rw [min_eq_left (by omega : a ≤ b)] at hl ⊢
    rw [← h]
    exact hl
  · rw [min_eq_right (by omega : b ≤ a)] at hl ⊢
    rw [← h]
    exact flip_link hl

theorem successor (hi : i ∈ P.vertices) :
    Links (B.cell i) (B.cell (L.next i)) (B.reserve i) :=
  B.neighbor (L.step hi) (B.slot_mem hi)

theorem previous (hi : i ∈ P.vertices) :
    Links (B.cell i) (B.cell (L.back i)) (B.predecessor i) :=
  B.neighbor (L.pred_step hi (B.interior i hi).1) (B.prev_mem hi)

theorem no_cross (h : P.stable A) (hi : i ∈ A) :
    ∀ e ∈ copies (B.outside A) B.label, e ∉ cutEdges (B.cell i) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_copies.mp he
  obtain ⟨hp,he⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hf⟩ := mem_sdiff.mp hp
  have h₁ : L.slot i ≠ p := fun hh => hf (mem_image.mpr ⟨i,hi,hh⟩)
  have h₂ : L.prev i ≠ p := fun hh => he (mem_image.mpr ⟨i,hi,hh⟩)
  have h₃ := L.step (h.1 hi)
  have h₄ := (B.interior i (h.1 hi)).1
  have hp' : i ≠ p ∧ i ≠ p+1 := by
    unfold Layout.slot Layout.prev Layout.back at *
    split at h₂ <;> omega
  obtain ⟨u,hu,v,hv,h'⟩ := B.links p hp
  rw [h',mem_cutEdges_pair]
  exact fun hh => hh.elim (fun h => disjoint_left.mp (B.disjoint _ _ hp'.1) h.1 hu)
    (fun h => disjoint_left.mp (B.disjoint _ _ hp'.2) h.1 hv)

theorem base_even (h : P.stable A) (hi : i ∈ A)
    (he : Even (crossings (B.cell i) B.fixed)) :
    Even (crossings (B.cell i) (B.fixed + copies (B.outside A) B.label)) := by
  have hem : (copies (B.outside A) B.label).filter (fun e => e ∈ cutEdges (B.cell i)) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro e hh
    exact B.no_cross h hi _ (Multiset.mem_filter.mp hh).1 (Multiset.mem_filter.mp hh).2
  unfold crossings
  rw [Multiset.filter_add,hem,add_zero]
  exact he

end Line
end Reservations.Paths.Polygon.Problem
