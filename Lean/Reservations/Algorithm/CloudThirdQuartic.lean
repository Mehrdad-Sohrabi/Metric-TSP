import CloudThirdLimit

/-! The two unrepresented configurations for the fixed-depth estimator. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem capped_four (hh : D.Distinct) (hc : D.Coordinates) (j i : J)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (hno : ¬D.special j i) : D.capped 3 [j] (D.mark j) four := by
  have hB : 0 ≤ four := by norm_num [four,eta]
  apply D.capped_children hc ht (hh.sep j) hr hB
  intro b k hk htop hns
  have quad (l : J) (hl : D.ht l < D.ht k) (hne : D.mark i ≠ D.mark k+D.mark l) :
      D.chances [l,k,i,j] ≤ four := by
    simpa only [chances,event,one_mul] using D.quad_bound hh hc j i k l ht hk hl hne
  by_cases hrep : D.Represented (D.mark j+D.value i b)
  · obtain ⟨c,l,z,he⟩ := (D.represented_iff htop).mp hrep
    obtain ⟨h₁,h₂⟩ := D.repr_from htop c z he
    exact D.capped_mono (D.capped_repr hc htop hns c z he) (quad l h₂ fun eq =>
      hno ⟨b,k,l,c,z,hk,h₂,h₁,eq⟩)
  apply D.capped_children hc htop hns hrep hB
  intro c l hl ht' hs'
  by_cases he : D.mark i = D.mark k + D.mark l
  · apply D.capped_refined hc ht' hs' hB
    intro t htl
    have hne : D.mark i ≠ D.mark k + D.mark t := by
      intro bad
      have e := hh.inj (add_left_cancel (he.symm.trans bad))
      exact htl.ne (congrArg D.ht e.symm)
    apply le_trans _ (quad t (htl.trans hl) hne)
    apply D.ev_mono D.bias D.bias_range
    intro x
    change D.event x [k,i,j] * miss (D.mark l) x * miss (D.mark t) x ≤
      D.event x [k,i,j] * miss (D.mark t) x
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (D.event_nonneg _ _) (miss_bounds _ _).2) (miss_bounds _ _).1
  exact D.capped_mono (D.capped_simple hc ht' hs') (quad l hl he)

theorem capped_special (hh : D.Distinct) (hc : D.Coordinates) (j i k l : J)
    (s b d : Bool) (_hk : D.ht k < D.ht i) (hl : D.ht l < D.ht k)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (ha : D.mark j+D.value i s = D.value k b+D.value l d)
    (hb : D.mark j+D.value i (!s) = D.value k (!b)+D.value l (!d)) :
    D.capped 3 [j] (D.mark j) (D.chances [k,i,j]) := by
  apply D.capped_children hc ht (hh.sep j) hr (D.chances_nonneg _)
  intro c m _ htop hns
  have he : c = s ∨ c = !s := by cases c <;> cases s <;> simp
  have hm : m = k := by
    apply D.inj
    rcases he with rfl|rfl
    · exact D.unique_top htop (D.repr_top b d hl ha)
    exact D.unique_top htop (D.repr_top (!b) (!d) hl hb)
  subst m
  exact D.capped_simple hc htop hns
end Reservations.Selection.System
