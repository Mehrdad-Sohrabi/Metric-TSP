import Reservations.ManuscriptScan

/-!
# The algebraic part of the nearest-bridge reduction, §13

For a separating bridge, let the two subspaces be spanned by the
retained rows on the two sides. The bridge belongs on both sides.
If the two side spans meet only at zero and the bridge, every
agreement with a far slot forces collapse or agreement with the bridge.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

structure BridgeCut (D : System I J A) (j : J) (b : A) where
  near : Submodule F A
  far : Submodule F A
  mark : D.mark j ∈ near
  cover : ∀ k, D.ht k < D.ht j → ∀ e, D.value k e ∈ near ∨ D.value k e ∈ far
  meet : ∀ a ∈ near, a ∈ far → a = 0 ∨ a = b

namespace BridgeCut
variable {j : J} {b : A} (C : D.BridgeCut j b)

theorem reduce {P : Finset I} (slots : ∀ i ∈ P, ∃ k c, D.ht k < D.ht j ∧ i = D.slot k c)
    {d : A} (hd : d ∈ C.far) (ha : D.mark j + d ∈ pins D.raw P) :
    D.mark j ∈ pins D.raw P ∨ D.mark j + b ∈ pins D.raw P := by
  let L := pins D.raw P
  have split : L ≤ (L ⊓ C.near) ⊔ (L ⊓ C.far) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨k,e,hk,rfl⟩ := slots i hi
    rcases C.cover k hk e with hl|hr
    · exact (le_sup_left : L ⊓ C.near ≤ (L ⊓ C.near) ⊔ (L ⊓ C.far)) ⟨pinned _ _ hi,hl⟩
    · exact (le_sup_right : L ⊓ C.far ≤ (L ⊓ C.near) ⊔ (L ⊓ C.far)) ⟨pinned _ _ hi,hr⟩
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp (split ha)
  have he : D.mark j + x = d + y := by
    calc
      D.mark j + x = D.mark j + (x+y) + y := by rw [add_assoc,add_assoc x,double_zero,add_zero]
      _ = d + y := by rw [eq,← add_assoc (D.mark j),double_zero,zero_add]
  have hf : D.mark j + x ∈ C.far := he.symm ▸ C.far.add_mem hd hy.2
  have restore : D.mark j + (D.mark j + x) = x := by rw [← add_assoc,double_zero,zero_add]
  rcases C.meet _ (C.near.add_mem C.mark hx.2) hf with h|h
  · rw [h,add_zero] at restore
    exact .inl (restore.symm ▸ hx.1)
  · rw [h] at restore
    exact .inr (restore.symm ▸ hx.1)

/-- A test whose sum with the mark is a retained row cannot be farther
away than the nearest bridge on its side. -/
theorem forced {d : A} (hd : d ∈ C.far) (dn : d ≠ 0) (db : d ≠ b)
    (mn : D.mark j ≠ 0) (mb : D.mark j ≠ b)
    (row : D.mark j + d ∈ C.near ∨ D.mark j + d ∈ C.far) : False := by
  rcases row with h|h
  · have hn := C.near.add_mem C.mark h
    rw [← add_assoc,double_zero,zero_add] at hn
    exact (C.meet _ hn hd).elim dn db
  · have hf := C.far.add_mem h hd
    rw [add_assoc,double_zero,add_zero] at hf
    exact (C.meet _ C.mark hf).elim mn mb

end BridgeCut
end Reservations.Selection.System
