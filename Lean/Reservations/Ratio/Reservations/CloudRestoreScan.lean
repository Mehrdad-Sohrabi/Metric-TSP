import Reservations.CloudRestoreRecord
import Reservations.TailCharges

/-! The restoration scan with a count of indistinguishable groups. -/
noncomputable section
namespace Reservations.Heads.Scan
open Finset Classical
set_option maxHeartbeats 1700000
variable {T X B V : Type} [LinearOrder T] [Fintype T] [Fintype V] [DecidableEq V]
  (S : Scan T X B) (group : B → Prop) (head : B → V) (W : T → Finset V)

local instance groupedWithBot : Fintype (WithBot T) := inferInstanceAs (Fintype (Option T))

omit [LinearOrder T] in
theorem grouped_bot_sum (f : WithBot T → ℝ) :
    (∑ t, f t) = f ⊥ + ∑ t : T, f t := by
  exact Fintype.sum_option (show Option T → ℝ from f)

omit [Fintype V] in
theorem grouped_paid (W₀ : Finset V) (t : T) :
    (∑ v ∈ W₀, ∑ u : WithBot T, if u ≤ (t : WithBot T) then S.charged group head u v else 0) =
    S.through S.buy t (fun b => group b ∧ head b ∈ W₀) := by
  rw [sum_comm,grouped_bot_sum]
  simp only [through,charged,bot_le,↓reduceIte,sum_const_zero,zero_add,WithBot.coe_le_coe]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u ≤ t <;> by_cases hg : group (S.atom u) <;> simp [h,hg]

theorem grouped_cap {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {b η : ℝ} {k : ℕ}
    (reps : Finset V) (size : reps.card ≤ k+1)
    (remote : ∀ A : Finset V, (∀ v ∈ A, ∀ w ∈ reps,
      ¬ ∀ t, S.selected group t → (v ∈ W t ↔ w ∈ W t)) → incident A ext ≤ b)
    (cuts : ∀ R : Finset V, R.Nonempty → 2 ≤ incident R ext + flux x R)
    (twin : V) (anchor : ∀ t, twin ∉ W t)
    (hη : 0 ≤ η) (hη' : η < 2)
    (includes : ∀ t, S.selected group t → head (S.atom t) ∈ W t)
    (carries : ∀ t, S.selected group t → ∀ u, u ≤ t → S.selected group u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u))
    (floor : ∀ t, S.selected group t → 2 / (2-η) * flux x (W t) ≤
       S.initial (S.row t) + S.through S.buy t (fun b => ¬ group b ∧ S.enters (S.row t) b)) :
    S.total S.buy group ≤ k + max 0 (b-1) := by
  have ht : S.total S.buy group = ∑ t : WithBot T, ∑ v, S.charged group head t v := by
    rw [grouped_bot_sum]
    simp only [total,charged,sum_const_zero,zero_add]
    apply sum_congr rfl
    intro t _
    by_cases hg : group (S.atom t) <;> simp [hg]
  rw [ht]
  refine grouped_record hx hs ext cuts (⊥ : WithBot T) (fun _ => bot_le)
    (S.shore group W) twin ?_ reps size ?_ (S.charged group head) (S.charged_nn group head)
    (fun _ => rfl) ?_ hη hη' ?_
  · intro t
    cases t with
    | bot => exact notMem_empty _
    | coe t =>
      by_cases h : S.selected group t <;> simp [shore,h,anchor]
  · intro A ha
    refine remote A fun v hv w hw same => ha v hv w hw ?_
    intro u
    cases u with
    | bot => simp [shore]
    | coe t =>
      by_cases h : S.selected group t
      · simp only [shore,ite_eq_left h,same t h]
      simp [shore,h]
  · intro a v h
    cases a with
    | bot => rfl
    | coe t =>
      simp only [charged]
      split
      · rename_i hh
        by_contra ne
        have hsel : S.selected group t := ⟨hh.1,lt_of_le_of_ne (S.nonneg t) (Ne.symm ne)⟩
        apply h
        simpa only [shore,ite_eq_left hsel,← hh.2] using includes t hsel
      rfl
  · intro t hn
    cases t with
    | bot => exact (hn rfl).elim
    | coe t =>
      by_cases sel : S.selected group t
      · simp only [shore,ite_eq_left sel,S.grouped_paid group head]
        linarith only [floor t sel, S.spare group head W sel (carries t sel),S.stop sel.2]
      simp [shore,sel,flux]

end Reservations.Heads.Scan

namespace Reservations.Heads
open Finset TSPGap Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} (U : Finset (Fin n))

theorem Scan.grouped_discarded {T X B : Type} [LinearOrder T] [Fintype T]
    (S : Scan T X B) (group : B → Prop) (head : B → Outside U)
    (W : T → Finset (Outside U)) (hx : x ∈ subtourLP n) (hu : U.Nonempty)
    {b : ℝ} {k : ℕ}
    (reps : Finset (Outside U)) (size : reps.card ≤ k+1)
    (remote : ∀ A : Finset (Outside U), (∀ v ∈ A, ∀ w ∈ reps,
      ¬ ∀ t, S.selected group t → (v ∈ W t ↔ w ∈ W t)) → pairSum x (ground U A) U ≤ b)
    (twin : Outside U) (anchor : ∀ t, twin ∉ W t)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 2)
    (includes : ∀ t, S.selected group t → head (S.atom t) ∈ W t)
    (carries : ∀ t, S.selected group t → ∀ u, u ≤ t → S.selected group u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u))
    (floor : ∀ t, S.selected group t →
       2 / (2-η) * pairSum x (ground U (W t)) (ground U (W t)ᶜ) ≤
       S.initial (S.row t) + S.through S.buy t (fun b => ¬ group b ∧ S.enters (S.row t) b)) :
    S.total S.buy group ≤ k + max 0 (b-1) := by
  refine S.grouped_cap group head W (x := flow U x)
    (fun i j => hx.1 _) (fun i j => ?_) (inputs U x) reps size ?_ (cuts_outside U hx hu)
    twin anchor hη hη' includes carries ?_
  · simp only [flow,Sym2.eq_swap]
  · intro A h
    rw [inputs_eq]
    exact remote A h
  · intro t h
    rw [flow_eq]
    exact floor t h

end Reservations.Heads
#print axioms Reservations.Heads.Scan.grouped_discarded
