import Reservations.PaperAdjustedStage
import Reservations.PaperAdjustedOrbit

/-!
# A mask event loses at most half to lower-panel overlap

The adjustment is made only to the lower bound. Both the actual
paying table and the owner plan remain unchanged.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1900000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {i j : J}

theorem small_overlap (p : D.Profile i) (hj : D.ht i < D.ht j)
    (yes : D.Represented (D.mark i)) (f : Draw J A) (nn : ∀ x s, 0 ≤ f x s)
    (inv : ∀ k, D.ht k < D.ht i → ∀ x s, f x (flip k s) = f x s)
    (support : ∀ x s, f x s ≠ 0 →
      x (D.mark i) = 0 ∧ (number p.code = 100 ∨ x (D.value i p.zero) = 1))
    (b C d : Bool) :
    D.stageMean j b C d (fun x s => f x s * smallDraw p x s) ≤
      (1/2) * D.stageMean j b C d f := by
  cases p with
  | empty no => exact (no yes).elim
  | single h =>
    let T := smallDraw (Profile.single h)
    have step (x : Mask A) (s : J → Bool) :
        orbit_sum h (fun x s => f x s * T x s) x s ≤ 2 * f x s := by
      rw [orbit_sum]
      simp only [inv h.i (h.earlier.trans h.below),inv h.k h.below,←mul_add]
      by_cases e : f x s = 0
      · simp [e]
      obtain ⟨on,t⟩ := support x s e
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (small_single h x s on t) (nn _ _)
    have h := D.stage_mono j b C d step
    rw [orbit_stage _ hj,D.stage_mul] at h
    unfold T at h
    linarith only [h]
  | double P =>
    let T := smallDraw (Profile.double P)
    have step (x : Mask A) (s : J → Bool) :
        eightSigns P (fun x s => f x s * T x s) x s ≤ 4 * f x s := by
      simp only [eightSigns,fourSigns,inv P.k (P.lt.trans P.top),
        inv P.l (P.lt'.trans P.top),inv P.i P.top,←mul_add]
      by_cases e : f x s = 0
      · simp [e]
      obtain ⟨on,t⟩ := support x s e
      rw [mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (small_double P x s on
        (t.resolve_left (by have := code_double P;omega))) (nn _ _)
    have h := D.stage_mono j b C d step
    rw [eight_stage _ hj,D.stage_mul] at h
    unfold T at h
    linarith only [h]

theorem event_flip (q : D.SinglePair j) {k : J} (hi : k ≠ q.i) (hk : k ≠ q.k)
    (n : ℕ) (x : Mask A) (s : J → Bool) :
    (Profile.single q).event n x (flip k s) = (Profile.single q).event n x s := by
  simp only [Profile.event,single_key,symbol,flip,hi.symm,hk.symm,↓reduceIte]

theorem bonus_overlap (q : D.SinglePair j) (p : D.Profile q.i)
    (yes : D.Represented (D.mark q.i)) {n : ℕ}
    (test : n = 55 ∧ number p.code = 100 ∨ n = 33)
    (Y : Mask A → ℝ) (nn : ∀ x, 0 ≤ Y x) (b C d : Bool) :
    D.stageMean j b C d (fun x s => ((Profile.single q).event n x s * Y x) * smallDraw p x s) ≤
      (1/2) * D.stageMean j b C d (fun x s => (Profile.single q).event n x s * Y x) := by
  refine small_overlap p (q.earlier.trans q.below) yes (fun x s => (Profile.single q).event n x s * Y x)
    (fun x _ => mul_nonneg (ind_nonneg _) (nn x)) ?_ ?_ b C d
  · intro k hk x s
    rw [event_flip q (D.ht_ne hk).symm (D.ht_ne (hk.trans q.earlier)).symm]
  intro x s ne
  have key : ((Profile.single q).item x s).key = n := by
    by_contra bad
    exact ne (by rw [Profile.event,ind_zeroP bad,zero_mul])
  rcases test with ⟨rfl,code⟩|rfl
  · exact ⟨(symbol_five.mp ((key55_iff q x s).mp key).1).1,.inl code⟩
  obtain ⟨on,v,_⟩ := symbol_three.mp ((key33_iff q x s).mp key).1
  exact ⟨on,.inr ((active_bit _ q.b on).trans v)⟩

end Reservations.Selection.System.Transfer
