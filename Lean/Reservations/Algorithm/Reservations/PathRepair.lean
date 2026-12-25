import Reservations.PairIncidence

/-!
# Simultaneous successor and chord repairs

The original path order is encoded by natural numbers. A chosen chord
may pass other selected vertices. At interior vertices all allowed
destinations lie in the closed interval. At a chosen far endpoint the
designated exclusion rules out the reverse chord. Both give a strict
decrease of the length of the connection used. These are local conditions
on the original strings, independent of joins and of repaired paths.
-/
noncomputable section
namespace Reservations.Paths
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

def segment (a b p : ℕ) : Prop := min a b ≤ p ∧ p ≤ max a b
def length (a b : ℕ) := max a b - min a b

theorem shorter {a s b j k : ℕ}
    (hs : (a+1 = s ∧ s ≤ b) ∨ (s+1 = a ∧ b ≤ s))
    (hj : segment s b j) (hk : segment a b k)
    (hn : j = b → k ≠ a) : length j k < length a b := by
  unfold segment at *
  unfold length
  omega

theorem chain {a b : ℕ} {P : ℕ → Prop}
    (h : ∀ p, min a b ≤ p → p < max a b → (P p ↔ P (p+1))) : P a ↔ P b := by
  have hh (m n : ℕ) (h₁ : m ≤ n) (h₂ : ∀ p, m ≤ p → p < n → (P p ↔ P (p+1))) :
      P m ↔ P n := by
    induction n, h₁ using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (ih (fun p h' h'' => h₂ p h' (by omega))).trans (h₂ n hn (by omega))
  rcases le_total a b with h'|h'
  · rw [min_eq_left h',max_eq_right h'] at h
    exact hh a b h' h
  · rw [min_eq_right h',max_eq_left h'] at h
    exact (hh b a h' h).symm

/-- A path order with selected unblocked tests. Separate paths can be
indexed in disjoint ranges. The segment condition specifies the actual
retained or reserved tree edge at each position used in a restoration. -/
structure Strings {n : ℕ} (ι : Type) (F : Edges n) where
  chosen : Finset ι
  cell : ℕ → Piece n
  pos : ι → ℕ
  next : ι → ℕ
  targets : ι → Finset ℕ
  reserved : ι → Label n
  allowed : ι → Labels n
  pieces : ∀ p, Joined F (cell p)
  disjoint : ∀ a b, a ≠ b → Disjoint (cell a) (cell b)
  successor : ∀ i ∈ chosen, Links (cell (pos i)) (cell (next i)) (reserved i)
  available : ∀ i ∈ chosen, reserved i ∈ allowed i
  positions : ∀ i ∈ chosen, ∀ e ∈ allowed i,
    ∃ b ∈ targets i, Links (cell (pos i)) (cell b) e
  oriented : ∀ i ∈ chosen, ∀ b ∈ targets i,
    (pos i+1 = next i ∧ next i ≤ b) ∨ (next i+1 = pos i ∧ b ≤ next i)
  chain_edges : ∀ i ∈ chosen, ∀ b ∈ targets i, ∀ p, min (next i) b ≤ p → p < max (next i) b →
    (∃ e ∈ F, Links (cell p) (cell (p+1)) e) ∨
    ∃ j ∈ chosen, (pos j = p ∧ next j = p+1) ∨ (pos j = p+1 ∧ next j = p)
  confined : ∀ i ∈ chosen, ∀ b ∈ targets i, ∀ j ∈ chosen,
    segment (next i) b (pos j) → ∀ k ∈ targets j, segment (pos i) b k
  designated : ∀ i ∈ chosen, ∀ j ∈ chosen, pos j ∈ targets i → pos i ∉ targets j

variable {n : ℕ} {ι : Type} {F : Edges n} {i j : ι} {e : Label n} {a b : ℕ}

namespace Strings
variable (P : Strings ι F)

def witness (i : ι) := P.cell (P.pos i)
def side (A : Piece n) (p : ℕ) := ∃ u ∈ P.cell p, u ∈ A

theorem side_of_mem {A : Piece n} (hF : ∀ e ∈ F, e ∉ cutEdges A)
    {u : Fin n} (hu : u ∈ P.cell a) : P.side A a ↔ u ∈ A := by
  refine ⟨?_,fun h => ⟨u,hu,h⟩⟩
  rintro ⟨v,hv,h⟩
  exact ((P.pieces a).same_side hF hv hu).mp h

theorem same_side {A : Piece n} (hF : ∀ e ∈ F, e ∉ cutEdges A)
    (h : Links (P.cell a) (P.cell b) e) :
    e ∉ cutEdges A ↔ (P.side A a ↔ P.side A b) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  rw [P.side_of_mem hF hu,P.side_of_mem hF hv,mem_cutEdges_pair]
  tauto

theorem allowed_cross (hi : i ∈ P.chosen) (he : e ∈ P.allowed i) :
    e ∈ cutEdges (P.witness i) := by
  obtain ⟨k,hk,u,hu,v,hv,rfl⟩ := P.positions i hi e he
  have h := P.oriented i hi k hk
  have hn : P.pos i ≠ k := by omega
  exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp (P.disjoint _ _ hn).symm hv⟩)

theorem allowed_loopless (hi : i ∈ P.chosen) (he : e ∈ P.allowed i) : ¬ e.IsDiag :=
  (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (P.allowed_cross hi he))).2

/-- Every selected edge has a noncrossing substitute (hit or repair).
A shortest substitute for a crossing reservation gives a contradiction. -/
theorem cut_restore {A : Piece n} (hF : ∀ e ∈ F, e ∉ cutEdges A)
    (h : ∀ i ∈ P.chosen, ∃ e ∈ P.allowed i, e ∉ cutEdges A) :
    ∀ i ∈ P.chosen, P.reserved i ∉ cutEdges A := by
  have aux (i) (hi : i ∈ P.chosen) :
      ∃ k ∈ P.targets i, P.side A (P.pos i) ↔ P.side A k := by
    obtain ⟨e,he,hn⟩ := h i hi
    obtain ⟨k,hk,he'⟩ := P.positions i hi e he
    exact ⟨k,hk,(P.same_side hF he').mp hn⟩
  have htargets (i : ι) : ∃ k : ℕ, i ∈ P.chosen →
      k ∈ P.targets i ∧ (P.side A (P.pos i) ↔ P.side A k) := by
    by_cases hi : i ∈ P.chosen
    · obtain ⟨k,hk,h'⟩ := aux i hi
      exact ⟨k,fun _ => ⟨hk,h'⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose k hk using htargets
  intro q hq hq'
  let bad := P.chosen.filter (fun j => P.reserved j ∈ cutEdges A)
  obtain ⟨i,hi,hm⟩ := bad.exists_min_image (fun j => length (P.pos j) (k j))
    ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨hki,he⟩ := hk i hi
  refine absurd hc ?_
  apply (P.same_side hF (P.successor i hi)).mpr
  refine he.trans (Iff.symm (chain (P := P.side A) ?_))
  intro p h₁ h₂
  rcases P.chain_edges i hi _ hki p h₁ h₂ with ⟨e,he,hL⟩|⟨j,hj,hj'⟩
  · exact (P.same_side hF hL).mp (hF _ he)
  have hJ : segment (P.next i) (k i) (P.pos j) := by
    unfold segment
    omega
  have hs := shorter (P.oriented i hi _ hki) hJ (P.confined i hi _ hki j hj hJ _ (hk j hj).1)
    (fun hh hn => P.designated i hi j hj (hh.symm ▸ hki) (hn ▸ (hk j hj).1))
  have hnc : P.reserved j ∉ cutEdges A :=
    fun h => hs.not_ge (hm j (mem_filter.mpr ⟨hj,h⟩))
  have hside := (P.same_side hF (P.successor j hj)).mp hnc
  rcases hj' with ⟨hp,hp'⟩|⟨hp,hp'⟩
  · rw [hp,hp'] at hside; exact hside
  · rw [hp,hp'] at hside; exact hside.symm

end Strings
end Reservations.Paths
