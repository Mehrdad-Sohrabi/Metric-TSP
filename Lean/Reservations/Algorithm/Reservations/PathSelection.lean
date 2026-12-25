import Reservations.PathDesignation

/-!
# Compatibility after excluding the designated direction
One cost per doubly selected soft edge suffices. The surviving targets
satisfy the two interval conditions used in simultaneous restoration.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem.Layout
open Finset Classical
set_option maxHeartbeats 1200000

variable {P : Problem} (L : Layout P) {A : Finset ℕ} {i j k b : ℕ}

def isOwner (i j : ℕ) := ∃ e : P.Soft, (L.owner e).val = i ∧ L.other e = j

def usable (A : Finset ℕ) (i : ℕ) :=
  (L.targets i).filter fun j => ¬ (j ∈ A ∧ L.isOwner i j)

theorem next_member (h : P.stable A) (hi : i ∈ A) : L.next i ∈ L.usable A i := by
  have hh := L.adjacent _ (h.1 hi)
  have hs := L.points _ (h.1 hi) _ hh
  refine mem_filter.mpr ⟨hh,fun he => h.2 _ hi _ he.1 ?_⟩
  exact (L.hard _ (h.1 hi) _ (h.1 he.1)).mpr (by unfold length; omega)

theorem order_eq {i j k b : ℕ} (h : ordered i j = ordered k b) :
    (i = k ∧ j = b) ∨ (i = b ∧ j = k) := by
  simp only [ordered,Prod.mk.injEq] at h
  omega

theorem exclusion (h : P.stable A) (hi : i ∈ A) (hj : j ∈ A)
    (he : j ∈ L.usable A i) : L.isOwner j i ∧ L.inward j i := by
  obtain ⟨hm,hn⟩ := mem_filter.mp he
  have hp := L.points _ (h.1 hi) _ hm
  have hlen : 2 ≤ length i j := by
    have hh : length i j ≠ 1 := fun he => h.2 _ hi _ hj ((L.hard _ (h.1 hi) _ (h.1 hj)).mpr he)
    unfold length at *
    omega
  let e : P.Soft := ⟨_,L.soft_edge (h.1 hi) (h.1 hj) hm hlen⟩
  obtain ⟨he,_,hin⟩ := L.owned e
  have he' : ordered i j = ordered (L.owner e).val (L.other e) := he
  rcases order_eq he' with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact (hn ⟨hj,e,ha.symm,hb.symm⟩).elim
  · exact ⟨⟨e,hb.symm,ha.symm⟩,by rw [hb,ha]; exact hin⟩

theorem one_direction (h : P.stable A) (hi : i ∈ A) (hj : j ∈ A)
    (he : j ∈ L.usable A i) : i ∉ L.usable A j :=
  fun hh => (mem_filter.mp hh).2 ⟨hi,(L.exclusion h hi hj he).1⟩

theorem confined (h : P.stable A) (hi : i ∈ A) (hb : b ∈ L.usable A i)
    (hj : j ∈ A) (hJ : segment (L.next i) b j) (hk : k ∈ L.usable A j) : segment i b k := by
  by_cases he : j = b
  · subst j
    have h' := (L.exclusion h hi hj hb).2 _ (mem_filter.mp hk).1
    unfold segment at h' ⊢
    omega
  have hp := L.points _ (h.1 hi) _ (mem_filter.mp hb).1
  unfold segment at hJ
  exact L.inside _ (h.1 hi) _ (mem_filter.mp hb).1 _ (h.1 hj)
    (by omega) (by omega) _ (mem_filter.mp hk).1

include L in
theorem separated (h : P.stable A) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    2 ≤ length i j := by
  have hh : length i j ≠ 1 := fun he => h.2 _ hi _ hj ((L.hard _ (h.1 hi) _ (h.1 hj)).mpr he)
  unfold length at *
  omega

end Reservations.Paths.Polygon.Problem.Layout
