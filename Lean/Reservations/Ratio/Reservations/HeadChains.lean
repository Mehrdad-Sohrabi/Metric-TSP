import Reservations.WallSupply
import Reservations.ScanEarlier

/-! # Comparing two positive tests that contain the same restored head -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V}
   {S : ∀ q, Finset (Test (V q))} (D : Diagram F H)
   (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
   {y : Rows S ⊕ Dir I → ℝ}

def inner (H : Cells (Cities n) V) (r : Rows S) := H.expand r.snd.val.inside
def outer (H : Cells (Cities n) V) (r : Rows S) := H.expand r.snd.val.outside

include D ok in
theorem expanded_chain (lam : Laminar y) {i j : Rows S}
    (hi : 0 < y (.inl i)) (hj : 0 < y (.inl j))
    (meet : (inner H i ∩ inner H j).Nonempty) :
    outer H i ⊆ outer H j ∨ outer H j ⊆ outer H i := by
  by_cases e : i.fst = j.fst
  · obtain ⟨q,i⟩ := i
    obtain ⟨r,j⟩ := j
    change q = r at e
    subst r
    obtain ⟨u,hu⟩ := meet
    obtain ⟨hi',hj'⟩ := mem_inter.mp hu
    obtain ⟨d,hd,he⟩ := (H.expand_iff (Z := i.val.inside)).mp hi'
    obtain ⟨k,hk,ht⟩ := (H.expand_iff (Z := j.val.inside)).mp hj'
    have eq := Option.some.inj (he.symm.trans ht)
    rcases lam q i j hi hj ⟨d,mem_inter.mpr ⟨hd,eq.symm ▸ hk⟩⟩ with h|h
    · exact Or.inl (H.expands h.2)
    · exact Or.inr (H.expands h.2)
  let a := H.loc D.connected ok i
  let b := H.loc D.connected ok j
  change (a.val.1 ∩ b.val.1).Nonempty at meet
  have ne : H.owner a ≠ H.owner b := by
    unfold a b
    rw [H.loc_owner,H.loc_owner]
    exact e
  rcases H.meet_chain meet with h|h
  · have h' : a.val ≤ b.val := H.nested (h.lt_of_ne ne) meet
    exact .inl h'.2
  · have h' : b.val ≤ a.val := H.nested (h.lt_of_ne ne.symm) (by rw [inter_comm]; exact meet)
    exact .inr h'.2

include D ok in
theorem back_tail (lam : Laminar y) {i j : Rows S}
    (hi : 0 < y (.inl i)) (hj : 0 < y (.inl j))
    (order : (outer H j).card ≤ (outer H i).card)
    {u v : Cities n} (hu : u ∈ inner H i) (hv : v ∉ outer H i)
    (meet : u ∈ inner H j) : v ∉ outer H j := by
  rcases expanded_chain D ok lam hi hj ⟨u,mem_inter.mpr ⟨hu,meet⟩⟩ with h|h
  · rwa [← eq_of_subset_of_card_le h order]
  exact fun h' => hv (h h')

end Reservations.Purchase.Offer
