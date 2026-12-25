import CloudCoverFairDonors
import CloudCoverJoinFirst
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The designation is sufficient to orient a mark in the first comparison.
The search uses an exact join on the induced signed prices at each sampled
input. It does not need the panel rows or the donor payments as arguments. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8600

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {P : Plan J A} {u : I → ℝ} {k : ℕ}

theorem designation (h : D.Donors P u) (x : Mask A) (s : J → Bool) (j : J) :
    maskedValue (x (D.mark j)) |(P x s).row (D.value j true)-(P x s).row (D.value j false)| =
      maskedValue (x (D.mark j))
        ((P x s).row (D.value j (s j))-(P x s).row (D.value j (!s j))) := by
  by_cases hm : x (D.mark j) = 0
  · have h₁ := h.active x s j true hm
    have h₂ := h.active x s j false hm
    have he := (h.localTests x s).small (D.value j true)
    have hf := (h.localTests x s).small (D.value j false)
    cases hs : s j <;> simp [maskedValue,hm,Panel.row,D.slot_ne,h₁,h₂,hs]
    · rw [abs_of_nonpos (by linarith [he.2,hf.2])]; ring
    · linarith only [he.2,hf.2]
  simp [maskedValue,hm]

variable [Fintype J] [Fintype I]
theorem donor_linear (h : D.Donors P u) (r t w : J → ℝ) (x : Mask A) (s : J → Bool) :
    D.firstValue u r t w x ((P x s).row ∘ D.raw) =
      linearPrice D.raw (D.pos s) (D.neg s) x (D.ordinary u r t) w ((P x s).row ∘ D.raw) := by
  rw [linearPrice,D.oriented_mark,firstValue]
  congr 1
  exact sum_congr rfl fun j _ => congrArg (w j * ·) (designation h x s j)

variable {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ}
    {B : Layout G n l} {L : Rows} (e : J ≃ Fin m)

theorem sampled_join {solve : JoinSolver} (hs : Solves solve)
    (hg : Cographic G edge D.raw) (h : D.Donors P u) (hh : D.Distinct) (g : D.Regular)
    (hu : D.UnmarkedSupport u) (hb : ErrorBound D P k) (q : ListsQueries D e L)
    (r t w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : Bits → I → ℚ) (M : Bits → List Item)
    (hM : ∀ v ∈ sample (D.n+m) L (2*k+3), Lists (M v) (B.item (fun a => d v (edge a))))
    (hd : ∀ v ∈ sample (D.n+m) L (2*k+3), ∀ i, let s := orientation D.n e v
      let x := mask D v
      (d v i:ℝ) = maskedWeight D.raw x (D.ordinary u r t) i +
        collect (D.pos s) (maskedWeight D.mark x w) i -
        collect (D.neg s) (maskedWeight D.mark x w) i) :
    ∃ v ∈ sample (D.n+m) L (2*k+3), ∃ y : Mask A,
      (∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked (select solve (n,M v))) ∧
      (∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < d v i)) ∧
      (∑ i, u i * ordinaryPrice (u i)) + (∑ j, D.donorPrice P j (w j) (r j) (t j)) ≤
        (D.val u r t w y + D.val u r t w (mask D v+y))/2 := by
  obtain ⟨v,hv,hf⟩ := sampled_first e h hh g hu hb q r t w
  let x := mask D v
  let s := orientation D.n e v
  have hc := (P x s).constraints D (h.localTests x s) g hh
  obtain ⟨y,hy,hz,hp⟩ := Layout.select_first (d:=d v) (edge:=edge)
    hs (hM v hv) hg (D.pos s) (D.neg s) x (D.ordinary u r t) w hw hc
    (by rw [D.oriented_mark]; exact hd v hv)
  rw [D.val_eq,D.val_eq,← donor_linear h] at hp
  exact ⟨v,hv,y,hy,hz,hf.trans hp⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.sampled_join
