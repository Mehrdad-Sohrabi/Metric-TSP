import Reservations.PaperCutPair

/-!
# Ordering the outward bridge directions of §13

A product of two cuts pointing in the same direction has the
derivative of the farther cut. Applying the pair identity to a
third cut gives transitivity, with no separate path choice.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1500000
variable {A V : Type} [AddCommGroup A] [Module F A]

theorem atom_eval (a x : A) (w : A → F) : atom a x * w x = atom a x * w a := by
  by_cases h : x = a <;> simp [atom,h]

namespace Display.Triad
variable {R : Display V A} {p : A →ₗ[F] F} {v b d e : A} {f g k : V → F}
    (h : R.Triad p v b f) (l : R.Triad p v d g)
include h l

theorem overlap (ne : b ≠ d) (same : R.start f v = R.start g v)
    (far : R.finish f d = 1) : R.Triad p v d (fun x => f x * g x) := by
  obtain ⟨hb,hd,pair⟩ := h.balance l ne same
  have off : R.finish g b = 0 := by
    rw [far] at pair
    exact add_right_cancel (pair.trans (zero_add _).symm)
  have join : R.start g v + R.finish f v = 1 := by
    rw [←same]
    have t : R.start f v - R.finish f v = 1 := h.crosses
    exact (by decide : ∀ a b : F, a-b=1 → a+b=1) _ _ t
  refine ⟨l.base,l.low,l.high,l.vo,l.off,l.nz,?_⟩
  intro x hx
  rw [R.product,mul_comm (R.finish f x),h.eq x hx,l.eq x hx,add_mul,add_mul,
    add_mul,add_mul,atom_eval v x (R.start g),atom_eval b x (R.start g),
    atom_eval (v+b) x (R.start g),atom_eval v x (R.finish f),
    atom_eval d x (R.finish f),atom_eval (v+d) x (R.finish f),
    (l.agree h ne.symm).1,(l.agree h ne.symm).2,←hb,←hd,far,off]
  simp only [mul_zero,mul_one,add_zero,←add_assoc,←mul_add,join]

theorem trans (r : R.Triad p v e k) (bd : b ≠ d) (de : d ≠ e)
    (s₁ : R.start f v = R.start g v) (s₂ : R.start g v = R.start k v)
    (far₁ : R.finish f d = 1) (far₂ : R.finish g e = 1) : R.finish f e = 1 := by
  have prod := h.overlap l bd s₁ far₁
  have same : R.start (fun x => f x * g x) v = R.start k v := by
    change R.start f v * R.start g v = R.start k v
    rw [s₁,←s₂]
    exact (by decide : ∀ t : F, t*t=t) _
  have cmp := (prod.balance r de same).2.2
  have orig := (l.balance r de s₂).2.2
  have eq := add_left_cancel (cmp.trans orig.symm)
  change R.finish f e * R.finish g e = R.finish g e at eq
  rwa [far₂,mul_one] at eq

end Display.Triad

namespace Display
variable {R : Display V A} {p : A →ₗ[F] F} {v : A}

theorem nearest (N : Finset A) (non : N.Nonempty) (pot : A → V → F)
    (tri : ∀ c ∈ N, R.Triad p v c (pot c))
    (same : ∀ c ∈ N, ∀ d ∈ N, R.start (pot c) v = R.start (pot d) v) :
    ∃ b ∈ N, ∀ d ∈ N, d = b ∨ R.finish (pot b) d = 1 := by
  let out := fun b => N.filter (fun d => d = b ∨ R.finish (pot b) d = 1)
  obtain ⟨b,hb,maximal⟩ := exists_max_image N (fun b => (out b).card) non
  refine ⟨b,hb,?_⟩
  intro d hd
  by_contra! wrong
  obtain ⟨ne,small⟩ := wrong
  have low := (binary _).resolve_right small
  have db := ((tri d hd).balance (tri b hb) ne (same d hd b hb)).2.2
  rw [low,zero_add] at db
  have sub : out b ⊆ out d := by
    intro e he
    obtain ⟨he',h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he',?_⟩
    rcases h with rfl|far
    · exact Or.inr db
    by_cases be : b = e
    · exact Or.inr (be ▸ db)
    exact Or.inr ((tri d hd).trans (tri b hb) (tri e he') ne be
      (same d hd b hb) (same b hb e he') db far)
  have mem : d ∈ out b := (eq_of_subset_of_card_le sub (maximal d hd)).symm ▸
    (show d ∈ out d from mem_filter.mpr ⟨hd,Or.inl rfl⟩)
  exact small ((mem_filter.mp mem).2.resolve_left ne)

end Display
end Reservations.Selection
