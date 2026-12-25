import Reservations.RestoreCharge
import Reservations.Twins

/-! # Applying the last-record bound to actual subtour cuts -/
noncomputable section
namespace Reservations.Heads
open Finset TSPGap Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} (U : Finset (Fin n))

abbrev Outside := ↥(Uᶜ)
def ground (R : Finset (Outside U)) := R.image (fun i => i.val)
def inputs (x : Sym2 (Fin n) → ℝ) (u : Outside U) := ∑ v ∈ U, x s(u.val,v)
def flow (x : Sym2 (Fin n) → ℝ) (u v : Outside U) := x s(u.val,v.val)

theorem ground_mem {i : Fin n} {R : Finset (Outside U)} :
    i ∈ ground U R ↔ ∃ hi : i ∈ Uᶜ, (⟨i,hi⟩ : Outside U) ∈ R := by
  rw [ground,mem_image]
  constructor
  · rintro ⟨⟨j,h⟩,hj,rfl⟩
    exact ⟨h,hj⟩
  · rintro ⟨h,hh⟩
    exact ⟨⟨i,h⟩,hh,rfl⟩

theorem ground_all : ground U univ = Uᶜ := by
  ext i
  simp [ground_mem]

theorem ground_sep (R : Finset (Outside U)) : Disjoint U (ground U R) := by
  refine disjoint_left.mpr fun i hi hh => ?_
  obtain ⟨h,_⟩ := (ground_mem U).mp hh
  exact mem_compl.mp h hi

theorem ground_compl (R : Finset (Outside U)) :
    (ground U R)ᶜ = U ∪ ground U Rᶜ := by
  ext i
  by_cases h : i ∈ U
  · simp [ground_mem,h]
  · simp [ground_mem,h]

theorem inputs_eq (R : Finset (Outside U)) :
    incident R (inputs U x) = pairSum x (ground U R) U := by
  unfold incident inputs pairSum ground
  rw [sum_image Subtype.val_injective.injOn]

theorem inputs_all :
    (∑ v, inputs U x v) = cutSum x U := by
  change incident univ (inputs U x) = _
  rw [inputs_eq,ground_all,pairSum_comm,← cutSum_eq_pairSum]

theorem flow_eq (R : Finset (Outside U)) :
    flux (flow U x) R = pairSum x (ground U R) (ground U Rᶜ) := by
  unfold flux flow pairSum ground
  rw [sum_image Subtype.val_injective.injOn]
  simp_rw [sum_image Subtype.val_injective.injOn]
  have h (W : Finset (Outside U)) (f : Outside U → ℝ) :
      (∑ i ∈ W, f i) = ∑ i, if i ∈ W then f i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [h R]
  apply sum_congr rfl
  intro v _
  rw [h Rᶜ]
  by_cases hv : v ∈ R <;> simp [hv]

theorem cuts_outside (hx : x ∈ subtourLP n) (hu : U.Nonempty) (R : Finset (Outside U))
    (hr : R.Nonempty) : 2 ≤ incident R (inputs U x) + flux (flow U x) R := by
  have h := (ground_sep U R)
  have ne : ground U R ≠ univ := by
    obtain ⟨i,hi⟩ := hu
    exact fun he => disjoint_left.mp h hi (he ▸ mem_univ _)
  have bound := hx.2.2 (ground U R) (hr.image _) ne
  rw [cutSum_eq_pairSum,ground_compl,pairSum_union_right x _ (ground_sep U _)] at bound
  rw [inputs_eq,flow_eq]
  exact bound

theorem Scan.discarded {T X B : Type} [LinearOrder T] [Fintype T]
    (S : Scan T X B) (group : B → Prop) (head : B → Outside U)
    (W : T → Finset (Outside U)) (hx : x ∈ subtourLP n) (hu : U.Nonempty)
    (twin : Outside U) (anchor : ∀ t, twin ∉ W t)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 2)
    (includes : ∀ t, S.selected group t → head (S.atom t) ∈ W t)
    (carries : ∀ t, S.selected group t → ∀ u, u ≤ t → S.selected group u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u))
    (floor : ∀ t, S.selected group t →
       2 / (2-η) * pairSum x (ground U (W t)) (ground U (W t)ᶜ) ≤
       S.initial (S.row t) + S.through S.buy t (fun b => ¬ group b ∧ S.enters (S.row t) b)) :
    S.total S.buy group ≤ min ((cutSum x U-2)/2) (max 0 (cutSum x U-2-η)/(2-η)) := by
  refine S.cap_for_family group head W (x := flow U x)
    (fun i j => hx.1 _) (fun i j => ?_) (inputs U x) ?_ (cuts_outside U hx hu)
    twin anchor hη hη' includes carries ?_
  · simp only [flow,Sym2.eq_swap]
  · rw [inputs_all]
    exact le_of_eq (by ring)
  · intro t h
    rw [flow_eq]
    exact floor t h

end Reservations.Heads
