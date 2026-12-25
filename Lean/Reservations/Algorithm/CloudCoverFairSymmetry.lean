import CloudCoverFairLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A law invariant under changing any one source bit has the
same local expectations as the polynomial list. No independence
assumption is made about the observed forms. -/
noncomputable section
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1150000
set_option maxRecDepth 7700

def Twist (n k : ℕ) (x y : Bits) : Prop :=
  ∀ i < n, y.contains i = if i = k then !x.contains i else x.contains i

theorem hit_ext (x y t : Bits) (h : ∀ i ∈ t, y.contains i = x.contains i) :
    hit y t = hit x t := by
  unfold hit
  rw [List.filter_congr h]

theorem hit_flip {n k : ℕ} {x y t : Bits} (h : Twist n k x y)
    (ht : settled n t = true) (hd : t.Nodup) (hk : k ∈ t) :
    hit y t = !hit x t := by
  induction t with
  | nil => contradiction
  | cons i t ih =>
    have hi := (settled_iff ..).mp ht
    have hs : settled n t = true := (settled_iff ..).mpr fun a ha => hi _ (by simp [ha])
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp hd
    rw [hit_cons,hit_cons,h i (hi i List.mem_cons_self)]
    rcases List.mem_cons.mp hk with rfl|hk
    · have eq : hit y t = hit x t := by
        apply hit_ext
        intro j hj
        rw [h j ((settled_iff ..).mp hs j hj),if_neg]
        rintro rfl
        exact hn hj
      rw [eq,if_pos rfl]
      cases x.contains k <;> cases hit x t <;> rfl
    have ne : i ≠ k := by rintro rfl;exact hn hk
    rw [if_neg ne,ih hs nd hk]
    cases x.contains i <;> cases hit x t <;> rfl

structure Symmetric (n : ℕ) (E : (Bits → ℝ) → ℝ) : Prop where
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c f, E (fun x => c * f x) = c * E f
  unit : E (fun _ => 1) = 1
  toggle : ∀ k < n, ∀ f g : Bits → ℝ,
    (∀ x y, Twist n k x y → f x = g y) → E f = E g

theorem Symmetric.law {n : ℕ} {E : (Bits → ℝ) → ℝ} (h : Symmetric n E)
    (L : Rows) (k : ℕ) : Law n L k E := by
  refine ⟨h.add,h.mul,?_⟩
  intro t ht
  by_cases empty : t = []
  · subst t
    rw [if_pos rfl,show char n [] = fun _ => 1 from funext (char_empty n)]
    exact h.unit
  rw [if_neg empty]
  have ok : t ∈ tests n L k := List.mem_filter.mpr ⟨ht,by simp [empty]⟩
  obtain ⟨_,nd,st⟩ := valid_tests n L k t ok
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil t empty
  have eq := h.toggle i ((settled_iff ..).mp st _ hi) (char n t)
    (fun y => (-1) * char n t y) (by
      intro x y hy
      unfold char
      rw [eval_eq _ _ t (support_fixed n L k t ht),eval_eq _ _ t (support_fixed n L k t ht),
        hit_flip hy st nd hi]
      cases hit x t <;> norm_num [sign])
  rw [h.mul] at eq
  linarith

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.Symmetric.law
