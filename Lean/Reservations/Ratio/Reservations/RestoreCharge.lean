import Reservations.RestoreScan

/-! # Charging one family of purchases at overlapping rows -/
noncomputable section
namespace Reservations.Heads.Scan
open Finset Classical
set_option maxHeartbeats 1700000
variable {T X B V : Type} [LinearOrder T] [Fintype T] [Fintype V] [DecidableEq V]
  (S : Scan T X B) (group : B → Prop) (head : B → V) (W : T → Finset V)

local instance : Fintype (WithBot T) := inferInstanceAs (Fintype (Option T))

omit [LinearOrder T] in
theorem bot_sum (f : WithBot T → ℝ) :
    (∑ t, f t) = f ⊥ + ∑ t : T, f t := by
  exact Fintype.sum_option (show Option T → ℝ from f)

def selected (t : T) := group (S.atom t) ∧ 0 < S.buy t

def shore (t : WithBot T) : Finset V :=
  match t with
  | ⊥ => ∅
  | (u : T) => if S.selected group u then W u else ∅

def charged (t : WithBot T) (v : V) : ℝ :=
  match t with
  | ⊥ => 0
  | (u : T) => if group (S.atom u) ∧ head (S.atom u) = v then S.buy u else 0

omit [Fintype V] in
theorem charged_nn (t : WithBot T) (v : V) : 0 ≤ S.charged group head t v := by
  cases t
  · exact le_rfl
  simp only [charged]
  split_ifs <;> first | exact le_rfl | exact S.nonneg _

omit [Fintype V] in
theorem paid (W₀ : Finset V) (t : T) :
    (∑ v ∈ W₀, ∑ u : WithBot T, if u ≤ (t : WithBot T) then S.charged group head u v else 0) =
    S.through S.buy t (fun b => group b ∧ head b ∈ W₀) := by
  rw [sum_comm,bot_sum]
  simp only [through,charged,bot_le,↓reduceIte,sum_const_zero,zero_add,WithBot.coe_le_coe]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u ≤ t <;> by_cases hg : group (S.atom u) <;> simp [h,hg]

omit [Fintype V] in
theorem spare {t : T} (_hs : S.selected group t)
    (carries : ∀ u, u ≤ t → S.selected group u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u)) :
    S.through S.buy t (fun b => group b ∧ head b ∈ W t) +
    S.through S.buy t (fun b => ¬ group b ∧ S.enters (S.row t) b) ≤
      S.through S.buy t (S.enters (S.row t)) := by
  unfold through
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  by_cases h : u ≤ t
  · by_cases hg : group (S.atom u)
    · by_cases hp : 0 < S.buy u
      · have he := carries u h ⟨hg,hp⟩
        by_cases hx : head (S.atom u) ∈ W t
        · simp [h,hg,hx,he hx]
        simp [h,hg,hx,ite_nonneg (S.nonneg u) (le_refl 0)]
      simp [le_antisymm (le_of_not_gt hp) (S.nonneg u)]
    simp [h,hg]
  simp [h]

theorem cap_for_family {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {e η : ℝ}
    (hu : ∑ v, ext v ≤ 2 + e)
    (cuts : ∀ R : Finset V, R.Nonempty → 2 ≤ incident R ext + flux x R)
    (twin : V) (anchor : ∀ t, twin ∉ W t)
    (hη : 0 ≤ η) (hη' : η < 2)
    (includes : ∀ t, S.selected group t → head (S.atom t) ∈ W t)
    (carries : ∀ t, S.selected group t → ∀ u, u ≤ t → S.selected group u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u))
    (floor : ∀ t, S.selected group t → 2 / (2-η) * flux x (W t) ≤
       S.initial (S.row t) + S.through S.buy t (fun b => ¬ group b ∧ S.enters (S.row t) b)) :
    S.total S.buy group ≤ min (e / 2) (max 0 (e-η) / (2-η)) := by
  have ht : S.total S.buy group = ∑ t : WithBot T, ∑ v, S.charged group head t v := by
    rw [bot_sum]
    simp only [total,charged,sum_const_zero,zero_add]
    apply sum_congr rfl
    intro t _
    by_cases hg : group (S.atom t) <;> simp [hg]
  rw [ht]
  refine restoration_by_last_record hx hs ext hu cuts (⊥ : WithBot T) (fun _ => bot_le)
    (S.shore group W) twin ?_ (S.charged group head) (S.charged_nn group head)
    (fun _ => rfl) ?_ hη hη' ?_
  · intro t
    cases t with
    | bot => exact notMem_empty _
    | coe t =>
      by_cases h : S.selected group t <;> simp [shore,h,anchor]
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
      · simp only [shore,ite_eq_left sel,S.paid group head]
        linarith only [floor t sel, S.spare group head W sel (carries t sel),S.stop sel.2]
      simp [shore,sel,flux]

end Reservations.Heads.Scan
