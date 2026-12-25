import Reservations.SpokeReached
import Reservations.PairKruskal

/-! Adding one edge can merge at most two of the pieces represented
by a set of contacts. Pieces without contacts do not enter the count. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules

theorem image_rank {ι α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset ι) (f : ι → α) (g : ι → β)
    (h : ∀ a ∈ A, ∀ b ∈ A, g a = g b → f a = f b) :
    (A.image f).card ≤ (A.image g).card := by
  let pick := fun y : ↥(A.image f) => (mem_image.mp y.property).choose
  have spec (y : ↥(A.image f)) : pick y ∈ A ∧ f (pick y) = y.val :=
    (mem_image.mp y.property).choose_spec
  rw [← card_attach]
  refine card_le_card_of_injOn (fun y => g (pick y))
    (fun y _ => mem_image_of_mem _ (spec y).1) ?_
  intro y _ z _ eq
  exact Subtype.ext ((spec y).2.symm.trans
    ((h _ (spec y).1 _ (spec z).1 eq).trans (spec z).2))

theorem one_merge {ι α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset ι) (f : ι → α) (g : ι → β) (u : α)
    (h : ∀ a ∈ A, ∀ b ∈ A, f a ≠ u → f b ≠ u → g a = g b → f a = f b) :
    (A.image f).card ≤ (A.image g).card + 1 := by
  let B := A.filter fun a => f a ≠ u
  have sub : A.image f ⊆ insert u (B.image f) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    by_cases e : f a = u
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨ha,e⟩)))
  have cmp := image_rank B f g (fun a ha b hb =>
    h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have inc := card_le_card (image_mono (f:=g) (show B ⊆ A from filter_subset _ _))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (cmp.trans inc) _))

variable {n : ℕ} {E F : Labels n} {a b u v : Fin n}

theorem span_eq_iff : spanAt E a = spanAt E b ↔ (edgeGraph E).Reachable a b := by
  constructor
  · intro h
    rw [← spanAt_mem,h]
    exact spanAt_mem.mpr (.refl _)
  exact fun h => congrArg compVerts (SimpleGraph.ConnectedComponent.sound h)

theorem span_insert (ha : spanAt E a ≠ spanAt E u) (hb : spanAt E b ≠ spanAt E u)
    (same : spanAt (insert s(u,v) E) a = spanAt (insert s(u,v) E) b) :
    spanAt E a = spanAt E b := by
  let G := edgeGraph E
  have chain : G.Reachable a b ∨ G.Reachable a v ∧ G.Reachable u b := by
    refine Bands.propagate_reachable (span_eq_iff.mp same)
      (fun z => G.Reachable a z ∨ G.Reachable a v ∧ G.Reachable u z) (.inl (.refl _)) ?_
    intro x y r edge
    obtain ⟨mem,ne⟩ := edgeGraph_adj.mp edge
    rcases mem_insert.mp mem with new|old
    · rcases Sym2.eq_iff.mp new with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases r with h|⟨h,_⟩
        · exact (ha (span_eq_iff.mpr h)).elim
        exact .inl h
      rcases r with h|⟨h,_⟩ <;> exact .inr ⟨h,.refl _⟩
    have next : G.Reachable x y := (edgeGraph_adj.mpr ⟨old,ne⟩).reachable
    exact r.imp (fun p => p.trans next) (fun p => ⟨p.1,p.2.trans next⟩)
  exact span_eq_iff.mpr (chain.resolve_right (fun h => hb (span_eq_iff.mpr h.2.symm)))

theorem span_add (A : Finset (Fin n)) (E F : Labels n) :
    (A.image (spanAt E)).card ≤ (A.image (spanAt (E ∪ F))).card + F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    rw [union_insert,card_insert_of_notMem he,← add_assoc]
    induction e using Sym2.ind with
    | _ u v =>
      have h := one_merge A (spanAt (E ∪ F)) (spanAt (insert s(u,v) (E ∪ F)))
        (spanAt (E ∪ F) u) (fun _ _ _ _ => span_insert)
      omega

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.span_add
