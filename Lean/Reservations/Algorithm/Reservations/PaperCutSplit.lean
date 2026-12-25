import Reservations.PaperCutPair

/-!
# The two side spans at a three-edge cut, §13

Multiplying a cut potential by a second potential splits every
dependence. The correction is in the span of the common upper edge
and the lower bridge. For a dependence of lower rows the common
upper coefficient vanishes.
-/
noncomputable section
namespace Reservations.Selection.Display
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000
variable {A V : Type} [AddCommGroup A] [Module F A]
variable (R : Display V A) (p : A →ₗ[F] F) (b : A) (f : V → F)

def side (c : F) : Submodule F A :=
  Submodule.span F {x | x ∈ R.rows ∧ p x = 0 ∧ (x = b ∨ R.finish f x = c)}

def piece (w : A → F) := rowSum R.rows (fun x => R.finish f x * w x)

theorem piece_add (w z : A → F) :
    R.piece f (fun x => w x + z x) = R.piece f w + R.piece f z := by
  simp only [piece,mul_add,rowSum_add]

theorem piece_atom {a : A} (ha : a ∈ R.rows) : R.piece f (atom a) = R.finish f a • a := by
  unfold piece
  simp only [mul_comm (R.finish f _),rowSum_atom_mul ha]

theorem side_off (c : F) {a : A} (h : a ∈ R.side p b f c) : p a = 0 := by
  exact LinearMap.mem_ker.mp ((Submodule.span_le.mpr
    (show {x | x ∈ R.rows ∧ p x = 0 ∧ (x = b ∨ R.finish f x = c)} ⊆
      (LinearMap.ker p : Set A) from fun _ he => he.2.1)) h)

namespace Triad
variable {R p b f} {v : A} (h : R.Triad p v b f)
include h

theorem split (w : A → F) (dep : rowSum R.rows w = 0) :
    ∃ x y : F, R.piece f w = x • v + y • b := by
  obtain ⟨g,hg⟩ := (R.cuts _).mp dep
  have eq : rowSum R.rows (R.slope (fun x => f x * g x)) =
      rowSum R.rows (fun a => R.slope f a * R.start g a + R.finish f a * w a) := by
    apply rowSum_congr
    intro a ha
    have slope : R.slope g a = w a := hg a ha
    rw [R.product,slope]
  rw [R.cancel,rowSum_add,h.weighted] at eq
  refine ⟨R.start g v + R.start g (v+b),R.start g b + R.start g (v+b),?_⟩
  have cancel : ∀ x y : A, 0 = x+y → y = x :=
    fun x y he => add_left_cancel (he.symm.trans (double_zero x).symm)
  have t := cancel _ _ eq
  rw [piece,t]
  simp only [add_smul,smul_add]
  abel

theorem split_low (w : A → F) (dep : rowSum R.rows w = 0)
    (off : p (R.piece f w) = 0) : ∃ y : F, R.piece f w = y • b := by
  obtain ⟨x,y,t⟩ := h.split w dep
  rw [t,map_add,map_smul,map_smul,h.off,h.vo,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero] at off
  exact ⟨y,by rw [t,off,zero_smul,zero_add]⟩

theorem repr_side {c : F} {a : A} (ha : a ∈ R.side p b f c) :
    ∃ w : A → F, rowSum R.rows w = a ∧ ∃ t : F, R.piece f w = c • a + t • b := by
  obtain ⟨w,hw,supp⟩ := span_rowSum (P:=fun x => p x = 0 ∧ (x = b ∨ R.finish f x = c)) ha
  refine ⟨w,hw,(R.finish f b - c) * w b,?_⟩
  have eq (x : A) : R.finish f x * w x = c * w x + ((R.finish f b - c) * w b) * atom b x := by
    by_cases xb : x = b
    · subst x
      simp [atom]
      ring
    simp only [atom,ite_eq_right xb,mul_zero,add_zero]
    by_cases wz : w x = 0
    · rw [wz,mul_zero,mul_zero]
    rw [(supp _ wz).2.resolve_left xb]
  simp only [piece,eq,rowSum_add,rowSum_scale,rowSum_atom h.low,hw]

theorem meet {a : A} (hn : a ∈ R.side p b f 0) (hf : a ∈ R.side p b f 1) :
    a = 0 ∨ a = b := by
  obtain ⟨w,hw,t,ht⟩ := h.repr_side hn
  obtain ⟨z,hz,s,hs⟩ := h.repr_side hf
  rw [zero_smul,zero_add] at ht
  rw [one_smul] at hs
  obtain ⟨u,hu⟩ := h.split_low (fun x => w x + z x)
    (by rw [rowSum_add,hw,hz,double_zero])
    (by simp only [piece_add,ht,hs,map_add,map_smul,h.off,R.side_off p b f _ hn,
      smul_zero,zero_add])
  rw [piece_add,ht,hs] at hu
  have eq : a = (u - t - s) • b := by
    rw [sub_smul,sub_smul,←hu]
    abel
  rcases binary (u-t-s) with e|e
  · exact Or.inl (by rw [eq,e,zero_smul])
  exact Or.inr (by rw [eq,e,one_smul])

theorem bridge (c : F) : b ∈ R.side p b f c :=
  Submodule.subset_span ⟨h.low,h.off,Or.inl rfl⟩

end Triad
end Reservations.Selection.Display
