import Reservations.PaperCutPair

/-!
# Laminarity of three-edge cuts in the projection

Normalize cut potentials by a common zero in each connected component,
where two vertices are equivalent if every potential with zero slope
agrees at them. This also accommodates disconnected displays. A product
of two normalized triad potentials is either zero or one of the factors.
-/
noncomputable section
namespace Reservations.Selection.Display
open Finset Parity Classical
set_option maxHeartbeats 1900000
variable {A V : Type} [AddCommGroup A] [Module F A] (R : Display V A)

def Same (x y : V) := ∀ f : V → F, (∀ a ∈ R.rows, R.slope f a = 0) → f x = f y

theorem same_refl (x : V) : R.Same x x := fun _ _ => rfl

def rootAt (x : V) : V := Classical.choose (show ∃ y, R.Same x y from ⟨x,R.same_refl x⟩)

theorem root_mem (x : V) : R.Same x (R.rootAt x) :=
  Classical.choose_spec (show ∃ y, R.Same x y from ⟨x,R.same_refl x⟩)

theorem root_congr {x y : V} (h : R.Same x y) : R.rootAt x = R.rootAt y := by
  have e : R.Same x = R.Same y := by
    funext z
    apply propext
    exact ⟨fun u f hf => (h f hf).symm.trans (u f hf), fun u f hf => (h f hf).trans (u f hf)⟩
  unfold rootAt
  congr 1

def orient (f : V → F) (x : V) := f x - f (R.rootAt x)

theorem orient_slope (f : V → F) {a : A} (ha : a ∈ R.rows) :
    R.slope (R.orient f) a = R.slope f a := by
  have he : R.Same (R.edge a).1 (R.edge a).2 := fun g hg => R.ends (hg a ha)
  unfold slope orient Cover.CycleTree.diff
  simp only [R.root_congr he]
  ring

theorem orient_zero (f : V → F) (x : V) : R.orient f (R.rootAt x) = 0 := by
  rw [orient,← R.root_congr (R.root_mem x),sub_self]

theorem cancel_normalized {f : V → F} (h : ∀ a ∈ R.rows, R.slope f a = 0)
    (z : ∀ x, f (R.rootAt x) = 0) (x : V) : f x = 0 :=
  (R.root_mem x f h).trans (z x)

namespace Triad
variable {R} {p : A →ₗ[F] F} {a b c d : A} {f g : V → F} (h : R.Triad p a b f)
include h

theorem orient : R.Triad p a b (R.orient f) :=
  { h with eq := fun x hx => (R.orient_slope f hx).trans (h.eq x hx) }

/-- On a three-edge cut, any binary selection agrees with a constant
selection except possibly at its vector sum. -/
theorem one_toggle (w : A → F) :
    ∃ q : F, ∀ z ∈ R.rows, z ≠ 0 →
      R.slope f z * w z = q * R.slope f z +
        atom (rowSum R.rows (fun x => R.slope f x * w x)) z := by
  rw [h.weighted w]
  have lin (z) (hz : z ∈ R.rows) : R.slope f z * w z =
        atom a z * w a + atom b z * w b + atom (a+b) z * w (a+b) := by
    rw [h.eq z hz,add_mul,add_mul]
    have t (v) : atom v z * w z = atom v z * w v := by
      by_cases e : z = v <;> simp [atom,e]
    rw [t a,t b,t (a+b)]
  rcases binary (w a) with x|x <;> rcases binary (w b) with y|y <;>
    rcases binary (w (a+b)) with z|z
  · exact ⟨0,fun t ht nt => by simp [lin t ht,x,y,z,atom,nt]⟩
  · exact ⟨0,fun t ht _ => by simp [lin t ht,x,y,z]⟩
  · exact ⟨0,fun t ht _ => by simp [lin t ht,x,y,z]⟩
  · exact ⟨1,fun t ht _ => by
      rw [lin t ht,h.eq t ht,x,y,z]
      simp only [zero_smul,one_smul,zero_add,mul_zero,mul_one,one_mul,
        show b+(a+b) = a by rw [add_comm a,← add_assoc,double_zero,zero_add]]
      rw [add_comm (_ + _) (atom a t),← add_assoc,← add_assoc,double_zero,zero_add]
      ⟩
  · exact ⟨0,fun t ht _ => by simp [lin t ht,x,y,z]⟩
  · exact ⟨1,fun t ht _ => by
      rw [lin t ht,h.eq t ht,x,y,z]
      simp only [zero_smul,one_smul,add_zero,mul_zero,mul_one,one_mul,
        show a+(a+b) = b by rw [← add_assoc,double_zero,zero_add]]
      rw [add_right_comm (atom a t + atom b t),add_assoc (atom a t) (atom b t),double_zero,add_zero]⟩
  · exact ⟨1,fun t ht _ => by
      rw [lin t ht,h.eq t ht,x,y,z]
      simp only [zero_smul,one_smul,add_zero,mul_zero,mul_one,one_mul]
      rw [add_assoc (atom a t + atom b t),double_zero,add_zero]⟩
  · exact ⟨1,fun t ht nt => by
      rw [lin t ht,h.eq t ht,x,y,z]
      simp [double_zero,atom,nt]⟩

theorem product_linear (k : R.Triad p c d g) (nz : ∀ a ∈ R.rows, a ≠ 0)
    (f0 : ∀ x, f (R.rootAt x) = 0) (g0 : ∀ x, g (R.rootAt x) = 0) :
    ∃ u v : F, ∀ x, f x * g x = u*f x + v*g x := by
  let U := fun x => R.slope f x * R.start g x
  let V' := fun x => R.slope g x * R.finish f x
  have hp (x) : R.slope (fun y => f y*g y) x = U x + V' x := by
    rw [R.product,mul_comm (R.finish f x)]
  have eq := R.cancel (fun y => f y*g y)
  change rowSum R.rows (fun x => R.slope (fun y => f y*g y) x) = 0 at eq
  simp only [hp,rowSum_add] at eq
  have same : rowSum R.rows U = rowSum R.rows V' :=
    add_right_cancel (eq.trans (double_zero _).symm)
  obtain ⟨u,hu⟩ := h.one_toggle (R.start g)
  obtain ⟨v,hv⟩ := k.one_toggle (R.finish f)
  refine ⟨u,v,fun x => sub_eq_zero.mp ?_⟩
  apply R.cancel_normalized (f := fun y => f y*g y - (u*f y + v*g y)) _ _ x
  · intro t ht
    have e : R.slope (fun y => f y*g y - (u*f y + v*g y)) t =
        R.slope (fun y => f y*g y) t - (u*R.slope f t + v*R.slope g t) := by
      unfold slope Cover.CycleTree.diff
      ring
    rw [e,hp]
    have hu' : U t = u * R.slope f t + atom (rowSum R.rows U) t := hu t ht (nz t ht)
    have hv' : V' t = v * R.slope g t + atom (rowSum R.rows V') t := hv t ht (nz t ht)
    rw [hu',hv',same,add_add_add_comm,double_zero,add_zero,sub_self]
  · intro t
    simp [f0,g0]

theorem laminar (k : R.Triad p c d g) (nz : ∀ a ∈ R.rows, a ≠ 0)
    (f0 : ∀ x, f (R.rootAt x) = 0) (g0 : ∀ x, g (R.rootAt x) = 0) :
    {x | f x = 1} ⊆ {x | g x = 1} ∨ {x | g x = 1} ⊆ {x | f x = 1} ∨
      Disjoint {x | f x = 1} {x | g x = 1} := by
  obtain ⟨u,v,hp⟩ := h.product_linear k nz f0 g0
  rcases binary u with hu|hu <;> rcases binary v with hv|hv
  · exact .inr (.inr (Set.disjoint_left.mpr fun {x} hx hy => by
      have := hp x
      simp [hu,hv,show f x = 1 from hx,show g x = 1 from hy] at this))
  · exact .inr (.inl fun {x} hx => by
      have := hp x
      simpa [hu,hv,show g x = 1 from hx] using this)
  · exact .inl fun {x} hx => by
      have := hp x
      simpa [hu,hv,show f x = 1 from hx] using this
  exact .inr (.inr (Set.disjoint_left.mpr fun {x} hx hy => by
    have := hp x
    simp [hu,hv,show f x = 1 from hx,show g x = 1 from hy,double_zero] at this))
end Triad
end Reservations.Selection.Display
#print axioms Reservations.Selection.Display.Triad.laminar
