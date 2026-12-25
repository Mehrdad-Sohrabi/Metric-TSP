import Reservations.AdjacencyHeads
import Reservations.PurchaseGraph

/-!
# The offer at one threshold, without auxiliary arcs

Given the heads of every adjacency and its allowed labels, the columns are
the primary copies of allowed labels with head in the designated head and
tail in the opposite side, and an extra copy of every ordered pair of
cities including the twin. There are no auxiliary arcs, so the offer is
admissible for any diagram. The offer satisfies the consistency conditions
of `Offer` and every column is `Good` once the allowed labels of an
adjacency cost at least its cheapest label and are not loops.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap Purchase Cover Cover.CycleTree
open scoped Classical

variable {n : ℕ} {L : Family n} {count : ℕ}

/-- Primary copies: a direction, an ordered label with head in the designated head of the
direction and tail in the opposite side, among the allowed labels. -/
def Primaries (heads : Fin count → Heads L) (labels : Fin count → Finset (Label n)) :=
  {p : Dir (Fin count) × (Fin n × Fin n) //
    s(p.2.1,p.2.2) ∈ labels p.1.1 ∧ p.2.1 ∈ ((heads p.1.1).head p.1.2).val ∧
      p.2.2 ∈ (heads p.1.1).side (!p.1.2)}

instance (heads : Fin count → Heads L) (labels : Fin count → Finset (Label n)) :
    Fintype (Primaries heads labels) := by
  unfold Primaries
  infer_instance

/-- The columns of the offer: primary copies and extra copies of all ordered pairs. -/
abbrev Columns (heads : Fin count → Heads L) (labels : Fin count → Finset (Label n)) :=
  Primaries heads labels ⊕ (Fin (n+1) × Fin (n+1))

/-- The offer with primary and extra copies only. -/
def offer (root : Fin n) (heads : Fin count → Heads L) (labels : Fin count → Finset (Label n)) :
    Offer n (Fin count) L.Node (Columns heads labels) where
  root := root
  owner i := (heads i).owner
  buy := Sum.elim (fun p => .primary p.val.1 s(p.val.2.1,p.val.2.2))
    (fun q => .extra (collapse root q))
  edge := Sum.elim (fun p => Physical.liftPair p.val.2) id
  old := Sum.elim (fun p => p.val.2) (fun q => (mergeMap root q.1,mergeMap root q.2))
  room _ := ⟨univ,L.top⟩
  arm _ _ _ := (root,root)
  primary := by
    rintro (p|q) d e h
    · simp only [Sum.elim_inl,Buy.primary.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl⟩
    · simp at h
  extra := by
    rintro (p|q) e h
    · simp at h
    · simp only [Sum.elim_inr,Buy.extra.injEq] at h
      exact h
  auxiliary := by
    rintro (p|q) A h <;> simp at h

variable (root : Fin n) (heads : Fin count → Heads L) (labels : Fin count → Finset (Label n))

/-- The offer has no auxiliary arcs. -/
theorem offer_no_aux (j : Columns heads labels) (A : Split n (Fin count)) :
    (offer root heads labels).buy j ≠ .auxiliary A := by
  rcases j with p|q <;> simp [offer]

/-- Every column is `Good` when the allowed labels are not loops and cost at least the
cheapest label of their adjacency. -/
theorem offer_good (c : Edge n → ℝ) (least : Fin count → Edge n)
    (loop : ∀ i, ∀ e ∈ labels i, ¬e.IsDiag) (cheap : ∀ i, ∀ e ∈ labels i, c (least i) ≤ c e) :
    ∀ j, ((offer root heads labels).buy j).Good c least := by
  rintro (p|q)
  · exact ⟨loop _ _ p.2.1,cheap _ _ p.2.1⟩
  · intro a h
    change collapse root q = some a at h
    unfold collapse at h
    split at h
    · simp at h
    · rename_i hne
      simp only [Option.some.injEq] at h
      subst h
      exact fun hd => hne (Sym2.mk_isDiag_iff.mp hd)

/-- A primary copy of an allowed label exists in each direction when the designated head
contains an end of an allowed label whose other end lies in the opposite side. -/
theorem offer_supply {d : Dir (Fin count)} {h t : Fin n} (hl : s(h,t) ∈ labels d.1)
    (hh : h ∈ ((heads d.1).head d.2).val) (ht : t ∈ (heads d.1).side (!d.2)) :
    ∃ j e, (offer root heads labels).buy j = .primary d e ∧
      (offer root heads labels).edge j = Physical.liftPair (h,t) :=
  ⟨.inl ⟨(d,(h,t)),hl,hh,ht⟩,_,rfl,rfl⟩

/-- Every ordered pair of cities has an extra copy. -/
theorem offer_extras (u v : Fin (n+1)) :
    ∃ j e, (offer root heads labels).buy j = .extra e ∧ (offer root heads labels).edge j = (u,v) :=
  ⟨.inr (u,v),_,rfl,rfl⟩

end Reservations.Laminar
