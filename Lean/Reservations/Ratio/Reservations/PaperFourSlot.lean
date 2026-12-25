import Reservations.PaperPartnerTriangle

/-!
# A four-slot mask atom

Four pairwise different slots have independent values if their sum
is nonzero. Smaller dependencies are already excluded by the single,
pair and triple slot constraints. This criterion will be applied to
w,w′,c,f only after checking the two distinct-owner conditions.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem four_slot_fresh (hh : D.Distinct) {a b c d : A}
    (ha : D.slotRow a) (hb : D.slotRow b) (hc : D.slotRow c) (hd : D.slotRow d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (total : a + b + c + d ≠ 0) : D.Fresh ![a,b,c,d] := by
  have low {v : A} (h : D.slotRow v) : D.Below D.n v := by
    obtain ⟨i,u,rfl⟩ := h
    exact D.value_below _ _
  have nonzero {v : A} (h : D.slotRow v) : v ≠ 0 := by
    obtain ⟨i,u,rfl⟩ := h
    exact D.value_nonzero _ _
  have two {u v : A} (ne : u ≠ v) : u+v ≠ 0 :=
    fun e => ne (add_right_cancel (e.trans (double_zero _).symm))
  have three {u v w : A} (hu : D.slotRow u) (hv : D.slotRow v) (hw : D.slotRow w) :
      u+v+w ≠ 0 := by
    obtain ⟨i,a,rfl⟩ := hu
    obtain ⟨j,b,rfl⟩ := hv
    obtain ⟨k,c,rfl⟩ := hw
    exact fun e => slot_add_slot_ne hh i j k a b c (add_right_cancel (e.trans (double_zero _).symm))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : x 0 • a + x 1 • b + x 2 • c + x 3 • d = 0 := by
      simpa [combination,Fin.sum_univ_succ,add_assoc] using hx
    rcases binary (x 0) with e₀|e₀ <;> rcases binary (x 1) with e₁|e₁ <;>
      rcases binary (x 2) with e₂|e₂ <;> rcases binary (x 3) with e₃|e₃ <;>
      simp only [e₀,e₁,e₂,e₃,zero_smul,one_smul,zero_add,add_zero] at h
    · funext i
      fin_cases i <;> assumption
    · exact (nonzero hd h).elim
    · exact (nonzero hc h).elim
    · exact (two cd h).elim
    · exact (nonzero hb h).elim
    · exact (two bd h).elim
    · exact (two bc h).elim
    · exact (three hb hc hd h).elim
    · exact (nonzero ha h).elim
    · exact (two ad h).elim
    · exact (two ac h).elim
    · exact (three ha hc hd h).elim
    · exact (two ab h).elim
    · exact (three ha hb hd h).elim
    · exact (three ha hb hc h).elim
    exact (total h).elim
  intro i
  fin_cases i
  · exact low ha
  · exact low hb
  · exact low hc
  exact low hd

theorem fresh_atom_four (reg : D.Regular) {a b c d : A} (fr : D.Fresh ![a,b,c,d])
    (g h u v : F) :
    D.E 0 (fun x => ind (x a = g ∧ x b = h ∧ x c = u ∧ x d = v)) = 1/16 := by
  let w : Fin 4 → F := ![g,h,u,v]
  let f := fun t : Fin 4 → F => ind (t = w)
  have e := uniform_precise reg fr f
  have eq (x : Mask A) : f (observe ![a,b,c,d] x) =
      ind (x a = g ∧ x b = h ∧ x c = u ∧ x d = v) := by
    apply ind_iff
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3⟩
    rintro ⟨a₀,a₁,a₂,a₃⟩
    funext l
    fin_cases l
    · exact a₀
    · exact a₁
    · exact a₂
    exact a₃
  rw [funext eq] at e
  rw [e]
  have count : (∑ t, f t) = 1 := by
    rw [Fintype.sum_eq_single w]
    · exact ind_oneP rfl
    intro t ht
    exact ind_zeroP ht
  rw [count]
  simp [F,ZMod.card]

end Reservations.Selection.System.Transfer
