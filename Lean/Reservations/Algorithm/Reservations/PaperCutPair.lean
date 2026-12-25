import Reservations.PaperCutDisplay

/-!
# Products of two three-edge cut potentials in §13

The common active edge determines a direction. Two triads in the
same direction put exactly one of their lower edges on the far side
of the other. On that side the product is the smaller cut.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1900000
variable {A V : Type} [AddCommGroup A] [Module F A]

theorem rowSum_atom_mul {U : Finset A} {a : A} (h : a ∈ U) (w : A → F) :
    rowSum U (fun x => atom a x * w x) = w a • a := by
  simp [rowSum,atom,ite_mul,ite_smul,h]

namespace Display
variable (R : Display V A) (p : A →ₗ[F] F) (v : A)

structure Triad (b : A) (f : V → F) : Prop where
  base : v ∈ R.rows
  low : b ∈ R.rows
  high : v+b ∈ R.rows
  vo : p v = 1
  off : p b = 0
  nz : b ≠ 0
  eq : ∀ x ∈ R.rows, R.slope f x = atom v x + atom b x + atom (v+b) x

namespace Triad
variable {R p v} {b d : A} {f g : V → F} (h : R.Triad p v b f)
include h

theorem low_ne : b ≠ v := fun z => zero_ne_one (h.off.symm.trans ((congrArg p z).trans h.vo))
theorem high_on : p (v + b) = 1 := by rw [map_add,h.vo,h.off,add_zero]
theorem high_ne : v + b ≠ v := fun z => h.nz (add_left_cancel (z.trans (add_zero v).symm))
theorem high_low : v + b ≠ b := fun z =>
  one_ne_zero (h.high_on.symm.trans ((congrArg p z).trans h.off))

theorem crosses : R.slope f v = 1 := by
  simp [h.eq _ h.base,atom,h.low_ne.symm,h.high_ne.symm]

theorem outside {a : A} (ha : a ∈ R.rows) (av : a ≠ v) (ab : a ≠ b)
    (ah : a ≠ v+b) : R.start f a = R.finish f a :=
  R.ends (by simp [h.eq a ha,atom,av,ab,ah])

theorem agree (k : R.Triad p v d g) (ne : b ≠ d) :
    R.start f d = R.finish f d ∧ R.start f (v+d) = R.finish f (v+d) := by
  have high : v+d ≠ b := fun z => one_ne_zero
    (k.high_on.symm.trans ((congrArg p z).trans h.off))
  have low : d ≠ v+b := fun z => zero_ne_one
    (k.off.symm.trans ((congrArg p z).trans h.high_on))
  exact ⟨h.outside k.low k.low_ne ne.symm low,
    h.outside k.high k.high_ne high (fun z => ne (add_left_cancel z.symm))⟩

theorem weighted (w : A → F) :
    rowSum R.rows (fun x => R.slope f x * w x) =
    w v • v + w b • b + w (v+b) • (v+b) := by
  have eq : rowSum R.rows (fun x => R.slope f x * w x) =
      rowSum R.rows (fun x => atom v x * w x + atom b x * w x + atom (v+b) x * w x) :=
    rowSum_congr fun x hx => by rw [h.eq x hx,add_mul,add_mul]
  rw [eq,rowSum_add,rowSum_add,rowSum_atom_mul h.base,rowSum_atom_mul h.low,
    rowSum_atom_mul h.high]

theorem balance (k : R.Triad p v d g) (ne : b ≠ d)
    (same : R.start f v = R.start g v) :
    R.finish g b = R.finish g (v+b) ∧ R.finish f d = R.finish f (v+d) ∧
    R.finish g b + R.finish f d = 1 := by
  have eq := R.cancel (fun x => f x * g x)
  have exp (x) : R.slope (fun y => f y * g y) x =
      R.slope f x * R.start g x + R.slope g x * R.finish f x := by
    rw [R.product,mul_comm (R.finish f x)]
  change rowSum R.rows (fun x => R.slope (fun y => f y * g y) x) = 0 at eq
  simp only [exp,rowSum_add,h.weighted,k.weighted,(k.agree h ne.symm).1,
    (k.agree h ne.symm).2] at eq
  have join : R.start g v + R.finish f v = 1 := by
    rw [←same]
    have t : R.start f v - R.finish f v = 1 := h.crosses
    exact (by decide : ∀ a b : F, a-b=1 → a+b=1) _ _ t
  have form : (R.start g v + R.finish f v + (R.finish g (v+b) + R.finish f (v+d))) • v +
      (R.finish g b + R.finish g (v+b)) • b + (R.finish f d + R.finish f (v+d)) • d = 0 := by
    rw [←eq]
    simp only [add_smul,smul_add]
    abel
  have q := congrArg p form
  simp only [map_add,map_smul,h.vo,h.off,k.off,smul_eq_mul,mul_one,mul_zero,add_zero,map_zero] at q
  rw [q,zero_smul,zero_add] at form
  have zero : R.finish g b + R.finish g (v+b) = 0 ∧ R.finish f d + R.finish f (v+d) = 0 := by
    rcases binary (R.finish g b + R.finish g (v+b)) with t|t <;>
      rcases binary (R.finish f d + R.finish f (v+d)) with u|u <;>
      simp [t,u,h.nz,k.nz] at form ⊢
    exact ne (add_right_cancel (form.trans (double_zero _).symm))
  rw [join] at q
  exact (by decide : ∀ a b c d : F, 1+(c+d)=0 → a+c=0 ∧ b+d=0 →
    a=c ∧ b=d ∧ a+b=1) _ _ _ _ q zero

end Triad
end Display
end Reservations.Selection
