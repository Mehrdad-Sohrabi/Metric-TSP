import Reservations.Paths
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
# Ear elimination in a polygon
A shortest diagonal with a nonempty interior cuts off a boundary vertex
whose only possible neighbors are its adjacent vertices. Filling that
boundary pair introduces no crossing, so the process can be iterated.
-/
noncomputable section
namespace Reservations.Paths.Polygon
open Finset Classical
set_option maxHeartbeats 1200000

def Outer (D : Finset ℕ) (G : ℕ → ℕ → Prop) :=
  (∀ x, ¬G x x) ∧ (∀ x y, G x y → G y x) ∧
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a < b → b < c → c < d → G a c → ¬G b d

def fill (G : ℕ → ℕ → Prop) (a b x y : ℕ) :=
  G x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

variable {D : Finset ℕ} {G : ℕ → ℕ → Prop} {a b j : ℕ}

theorem Outer.filled (h : Outer D G) (hab : a < b)
    (hem : ∀ z ∈ D.erase j, a < z → b ≤ z) :
    Outer (D.erase j) (fill G a b) := by
  refine ⟨?_,?_,?_⟩
  · rintro x (hh|⟨rfl,h'⟩|⟨rfl,h'⟩)
    · exact h.1 _ hh
    · omega
    · omega
  · intro x y hh
    rcases hh with hh|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (h.2.1 _ _ hh)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  · intro w hw x hx y hy z hz h₁ h₂ h₃ hwy hxz
    have hw' := (mem_erase.mp hw).2
    have hx' := (mem_erase.mp hx).2
    have hy' := (mem_erase.mp hy).2
    have hz' := (mem_erase.mp hz).2
    have hu := hem x hx
    have hv := hem y hy
    rcases hwy with hwy|hwy|hwy <;> rcases hxz with hxz|hxz|hxz
    · exact h.2.2 _ hw' _ hx' _ hy' _ hz' h₁ h₂ h₃ hwy hxz
    all_goals omega

theorem next_vertex (_ha : a ∈ D) (hb : b ∈ D) (h : a < b) :
    ∃ j ∈ D, a < j ∧ j ≤ b ∧ ∀ z ∈ D, a < z → j ≤ z := by
  let T := D.filter fun z => a < z
  have hn : T.Nonempty := ⟨b,mem_filter.mpr ⟨hb,h⟩⟩
  obtain ⟨hj,hj'⟩ := mem_filter.mp (T.min'_mem hn)
  exact ⟨_,hj,hj',T.min'_le b (mem_filter.mpr ⟨hb,h⟩),
    fun z hz hh => T.min'_le z (mem_filter.mpr ⟨hz,hh⟩)⟩

theorem ear (h : Outer D G) (hn : 3 ≤ D.card) :
    ∃ j ∈ D, ∃ l ∈ D.erase j, ∃ r ∈ D.erase j, l < r ∧
      (∀ z ∈ D, G j z → z = l ∨ z = r) ∧ Outer (D.erase j) (fill G l r) := by
  have hne : D.Nonempty := card_pos.mp (by omega)
  let lo := D.min' hne
  let hi := D.max' hne
  have h₀ : lo ∈ D := D.min'_mem hne
  have h₁ : hi ∈ D := D.max'_mem hne
  have bound (z) (hz : z ∈ D) : lo ≤ z ∧ z ≤ hi := ⟨D.min'_le z hz,D.le_max' z hz⟩
  have inner : ∃ j ∈ D, lo < j ∧ j < hi := by
    by_contra hh
    have hs : D ⊆ {lo,hi} := by
      intro z hz
      have hl := bound z hz
      rw [mem_insert,mem_singleton]
      by_contra! h'
      exact hh ⟨z,hz,by omega,by omega⟩
    have hc := card_le_card hs
    have ht := card_insert_le lo ({hi} : Finset ℕ)
    rw [card_singleton] at ht
    omega
  let T := (D ×ˢ D).filter fun (p : ℕ × ℕ) =>
    (∃ j ∈ D, p.1 < j ∧ j < p.2) ∧ (G p.1 p.2 ∨ p.1 = lo ∧ p.2 = hi)
  have hT : T.Nonempty := ⟨(lo,hi),mem_filter.mpr
    ⟨mem_product.mpr ⟨h₀,h₁⟩,inner,.inr ⟨rfl,rfl⟩⟩⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := T.exists_min_image (fun p => p.2-p.1) hT
  obtain ⟨hab,⟨v,hv,hav,hvb⟩,he⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  change a ∈ D at ha
  change b ∈ D at hb
  change a < v at hav
  change v < b at hvb
  change G a b ∨ a = lo ∧ b = hi at he
  obtain ⟨j,hj,haj,hjv,hj'⟩ := next_vertex ha hv hav
  obtain ⟨r,hr,hjr,hrb,hr'⟩ := next_vertex hj hb (hjv.trans_lt hvb)
  refine ⟨j,hj,a,mem_erase.mpr ⟨haj.ne,ha⟩,r,mem_erase.mpr ⟨hjr.ne.symm,hr⟩,
    haj.trans hjr,?_,h.filled (haj.trans hjr) ?_⟩
  · intro z hz hG
    have hne : j ≠ z := fun h' => h.1 j (h'.symm ▸ hG)
    have hbound : a ≤ z ∧ z ≤ b := by
      rcases he with he|⟨h₁,h₂⟩
      · exact ⟨le_of_not_gt (fun h' => h.2.2 z hz a ha j hj b hb h' haj (by omega)
          (h.2.1 _ _ hG) he),le_of_not_gt (fun h' => h.2.2 a ha j hj b hb z hz haj
            (by omega) h' he hG)⟩
      · rw [h₁,h₂]
        exact bound z hz
    by_cases hh : z = a
    · exact .inl hh
    have hzj := hj' z hz (by omega)
    have hzr := hr' z hz (by omega)
    refine .inr (le_antisymm (le_of_not_gt fun h' => ?_) hzr)
    have ht : (j,z) ∈ T := mem_filter.mpr
      ⟨mem_product.mpr ⟨hj,hz⟩,⟨r,hr,hjr,h'⟩,.inl hG⟩
    have hsmall : b-a ≤ z-j := hmin _ ht
    omega
  · intro z hz h'
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact hr' z hz (lt_of_le_of_ne (hj' z hz h') hne.symm)

end Reservations.Paths.Polygon
