import CloudThirdPlay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The greedy score minimizer followed by a quotient join. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {u : I → ℝ} {r t w : J → ℝ}
    {row : I → Row} {own : J → Owner}

def RatesThird (D : System I J A) (p : Book) (own : J → Owner)
    (H : J → Hint J) (u : I → ℝ) (r t w : J → ℝ) (f : Rater) : Prop :=
  ∀ (k : ℕ), k ≤ D.n → ∀ (z : Record) (x : Mask A) (s : J → Bool),
    CorrectMask D p z.1 x → (∀ j, z.2.contains (own j).1.1 = s j) →
    (f p k z : ℝ) = D.thirdCost k x s H u r t w

theorem toss_floor (k : ℕ) (x : Mask A) (s : J → Bool) (g : Mask A → (J → Bool) → ℝ)
    (b : ℝ) (h₀ : b ≤ g x s) (h₁ : b ≤ g x (D.turn k s))
    (h₂ : b ≤ g (x+D.test k) s) (h₃ : b ≤ g (x+D.test k) (D.turn k s)) :
    b ≤ D.toss k x s g := by
  rw [← D.toss_const k x s b]
  apply D.toss_compare
  intro y hy
  rcases hy with rfl|rfl
  · exact add_le_add h₀ h₁
  exact add_le_add h₂ h₃

namespace Reads
variable (h : Reads p D e B edge (D.ordinary u r t) w row own)
    (hh : D.Distinct) (hc : D.Coordinates) (hb : ∀ i, D.Below D.n (D.raw i))
    {H : J → Hint J} (ha : ∀ j, D.advised j (H j)) {f : Rater}
    (hf : RatesThird D p own H u r t w f)
include h hh hc hb ha hf

theorem advance_spec (k : ℕ) (hk : k < D.n) (z : Record) :
    (f p (k+1) (advance f p z k) : ℝ) ≤ f p k z := by
  let x := mask D z.1
  let s := fun j => z.2.contains (own j).1.1
  have hx : CorrectMask D p z.1 x := h.mask_correct _
  have hs (j) : z.2.contains (own j).1.1 = s j := rfl
  have hk' : k < p.1.1 := by rw [h.width];omega
  have hx' := mask_switch hx hk'
  have hs' := h.turn_spec hb hs k
  have hle (a b : Bool) : (f p (k+1) (advance f p z k) : ℝ) ≤ f p (k+1) (alter p z k a b) :=
    Rat.cast_le.mpr (advance_le f p z k a b)
  rw [hf k hk.le z x s hx hs]
  apply le_trans _ (D.third_toss k x s H u r t w hh hc hk ha)
  exact toss_floor k x s _ _
    ((hle false false).trans_eq (hf _ hk _ _ _ hx hs))
    ((hle false true).trans_eq (hf _ hk _ _ _ hx hs'))
    ((hle true false).trans_eq (hf _ hk _ _ _ hx' hs))
    ((hle true true).trans_eq (hf _ hk _ _ _ hx' hs'))

theorem solveTo_spec (k : ℕ) (hk : k ≤ D.n) :
    (f p k (solveTo f p k) : ℝ) ≤ D.thirdCost 0 0 (fun _ => false) H u r t w := by
  induction k with
  | zero =>
    exact (hf 0 hk ([],[]) 0 (fun _ => false) (mask_zero D p) (fun j => rfl)).le
  | succ k ih =>
    rw [solveTo,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (h.advance_spec hh hc hb ha hf k hk _).trans (ih (by omega))

theorem runWith_spec {solve : JoinSolver} (hs : Solves solve) (hg : Cographic G edge D.raw)
    (hu : D.UnmarkedSupport u) (hw : ∀ j, 0 ≤ w j) :
    ∃ z ∈ runWith f solve p, ∃ y : Mask A, Encoded D row z y ∧
      D.third u r t w ≤ D.val u r t w y +
        1/1000000000*((∑ i, |u i|) + ∑ j, (|w j|+|r j|+|t j|)) := by
  let z := solveTo f p D.n
  let x := mask D z.1
  let s := fun j => z.2.contains (own j).1.1
  have hx : CorrectMask D p z.1 x := h.mask_correct _
  have hsd (j) : z.2.contains (own j).1.1 = s j := rfl
  have hq (i) : eval p.1.1 z.1 (row i).2.1 = true ↔ x (D.raw i) = 1 := by
    rw [h.form]; exact hx _ (hb i)
  have he := ((hf D.n le_rfl z x s hx hsd).symm.le).trans
    (h.solveTo_spec hh hc hb ha hf D.n le_rfl)
  have h₀ := D.third_conclude x s H u r t w hh hc ha hb hu hw he
  obtain ⟨v,hv,y,hy,hp⟩ := h.clearTrials_spec hs hg hc hb hq hsd
  exact ⟨v,List.mem_flatMap.mpr ⟨D.n,List.mem_range.mpr (by rw [h.width];omega),hv⟩,y,hy,
    h₀.trans (add_le_add hp le_rfl)⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.runWith_spec
