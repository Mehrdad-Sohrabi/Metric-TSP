import Reservations.CloudCycleChecked
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Unrestricted witness cuts and the test before ancestor retention

The list encoding always supplies the whole set and singletons. Neither
changes admissibility at a nonempty region. In the two-source test the
origin must be the region itself, so every applicable chain stops there. -/
noncomputable section
namespace Reservations.Laminar.WallAudit.Checked
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadTripod
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) (hc : IsMetric c) {K₀ : Finset (Label n)}
  (hK : IsKruskal (-c) K₀) (r : Fin n)
  (B : Finset (Fin n) → Prop) {D : Finset (Fin n)}

theorem free_admissible (hne : D.Nonempty)
    (trivial : ∀ U, B U → U = D ∨ U = univ ∨ U.card = 1)
    (I : Finset (Fin n)) :
    Witness.admissible (d:=d) hn r B D I ↔
      Witness.admissible (d:=d) hn r (fun _ => False) D I := by
  constructor
  · exact fun h => ⟨h.1,fun _ _ _ no => False.elim no,h.2.2⟩
  refine fun h => ⟨h.1,?_,h.2.2⟩
  intro U _ lt hu
  rcases trivial U hu with eq|rfl|one
  · exact (lt.2 eq.le).elim
  · exact subset_univ _
  have := card_lt_card lt
  have := card_pos.mpr hne
  omega

private theorem own_star (hb : B D) (A : Adjacency d) (f : Label n → ℝ)
    (b : Bool) (here : sideOf A b = D) :
    (starOf hn (keep:=B) A f r b).val = D := by
  let F := ofBands d hn
  let p := sideNode hn A b
  have fixed (w : Finset (Fin n) → ℝ) : (F.chain B w p).val = D := by
    have seed : B (F.chainSeq B w p 0).val := by
      change B (sideOf A b)
      exact here.symm ▸ hb
    have eq := Family.chainSeq_stable seed p.val.card
    rw [zero_add] at eq
    exact (congrArg Subtype.val eq).trans here
  unfold starOf
  apply fixed

theorem own_fits (hb : B D) (S : WallSplit C D) (A : Finset (Fin n)) (i : Rows C) :
    fits (T:=T) hn C L hc hK r B S A i ↔
    fits (T:=T) hn C L hc hK r (aboveKeep (fun _ => False) D) S A i := by
  unfold fits
  refine and_congr_left fun h => ?_
  simp only [flexDirs,mem_filter,own_star hn r B hb _ _ _ h.1,
    own_star hn r _ (aboveKeep_self (fun _ => False) D) _ _ _ h.1]

theorem own_second (hne : D.Nonempty) (hb : B D)
    (trivial : ∀ U, B U → U = D ∨ U = univ ∨ U.card = 1) :
    second (T:=T) hn C L hc hK r B D ↔
    second (T:=T) hn C L hc hK r (aboveKeep (fun _ => False) D) D := by
  have plain (U) (hu : aboveKeep (fun _ => False) D U) :
      U = D ∨ U = univ ∨ U.card = 1 := by
    rcases hu with h|⟨_,no⟩|h
    · exact .inl h
    · exact False.elim no
    exact .inr (.inr h)
  unfold second
  apply forall_congr'
  intro I
  rw [free_admissible (d:=d) hn r B hne trivial,free_admissible (d:=d) hn r _ hne plain]
  simp only [own_fits (T:=T) hn C L hc hK r B hb]

end Reservations.Laminar.WallAudit.Checked
#print axioms Reservations.Laminar.WallAudit.Checked.own_second
