import Reservations.PaperRawCounts
import Reservations.Contraction

/-!
# Vertex potentials on a finite set of projected rows, §13

Retain a single occurrence of each requested nonzero row, contracting
all other edges. The resulting cut criterion is indexed by row value.
-/
noncomputable section
namespace Reservations.Selection
open Cover.CycleTree (Represents diff shrink ties chi)
open Finset
open Parity
open scoped Classical
set_option maxHeartbeats 1800000
variable {A V E : Type} [AddCommGroup A] [Module F A]

def rowSum (U : Finset A) (w : A → F) := ∑ a ∈ U, w a • a

def atom (a : A) (x : A) : F := if x = a then 1 else 0

theorem rowSum_add (U : Finset A) (w z : A → F) :
    rowSum U (fun a => w a + z a) = rowSum U w + rowSum U z := by
  simp only [rowSum,add_smul,sum_add_distrib]

theorem rowSum_scale (U : Finset A) (c : F) (w : A → F) :
    rowSum U (fun a => c * w a) = c • rowSum U w := by
  simp only [rowSum,mul_smul,smul_sum]

theorem rowSum_atom {U : Finset A} {a : A} (h : a ∈ U) :
    rowSum U (atom a) = a := by
  simp [rowSum,atom,ite_smul,h]

theorem rowSum_pair {U : Finset A} {a b : A} (ha : a ∈ U) (hb : b ∈ U) (c d : F) :
    rowSum U (fun x => c * atom a x + d * atom b x) = c • a + d • b := by
  rw [rowSum_add,rowSum_scale,rowSum_scale,rowSum_atom ha,rowSum_atom hb]

theorem rowSum_congr {U : Finset A} {w z : A → F} (h : ∀ a ∈ U, w a = z a) :
    rowSum U w = rowSum U z := sum_congr rfl fun a ha => by rw [h a ha]

theorem rowSum_zero {U : Finset A} {w : A → F} (h : ∀ a ∈ U, w a = 0) :
    rowSum U w = 0 := sum_eq_zero fun a ha => by rw [h a ha,zero_smul]

theorem rowSum_mem (U : Finset A) (w : A → F) {M : Submodule F A}
    (h : ∀ a ∈ U, w a ≠ 0 → a ∈ M) : rowSum U w ∈ M := by
  refine M.sum_mem fun a ha => ?_
  by_cases hw : w a = 0
  · rw [hw,zero_smul]
    exact M.zero_mem
  exact M.smul_mem _ (h a ha hw)

theorem span_rowSum {U : Finset A} {P : A → Prop} {a : A}
    (ha : a ∈ Submodule.span F {x | x ∈ U ∧ P x}) :
    ∃ w : A → F, rowSum U w = a ∧ ∀ x, w x ≠ 0 → P x := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    refine ⟨atom a,rowSum_atom h.1,?_⟩
    intro x hx
    by_cases e : x = a
    · exact e.symm ▸ h.2
    exact (hx (ite_eq_right e)).elim
  | zero =>
    exact ⟨fun _ => 0,rowSum_zero (fun _ _ => rfl),fun _ h => (h rfl).elim⟩
  | add a b _ _ iha ihb =>
    obtain ⟨w,hw,sw⟩ := iha
    obtain ⟨z,hz,sz⟩ := ihb
    refine ⟨fun x => w x + z x,by rw [rowSum_add,hw,hz],?_⟩
    intro x h
    by_cases he : w x = 0
    · simp only [he,zero_add] at h
      exact sz _ h
    exact sw _ he
  | smul c a _ ih =>
    obtain ⟨w,hw,sw⟩ := ih
    exact ⟨fun x => c*w x,by rw [rowSum_scale,hw],fun x h =>
      sw x (fun e => h (by simp only [e,mul_zero]))⟩

structure Display (V A : Type) [AddCommGroup A] [Module F A] where
  rows : Finset A
  edge : A → V × V
  cuts : ∀ w : A → F, rowSum rows w = 0 ↔
    ∃ f : V → F, ∀ a ∈ rows, diff f (edge a) = w a

namespace Display
variable (R : Display V A)

def slope (f : V → F) (a : A) : F := diff f (R.edge a)
def start (f : V → F) (a : A) : F := f (R.edge a).1
def finish (f : V → F) (a : A) : F := f (R.edge a).2

theorem ends {f : V → F} {a : A} (eq : R.slope f a = 0) : R.start f a = R.finish f a :=
  sub_eq_zero.mp eq

theorem cancel (f : V → F) : rowSum R.rows (R.slope f) = 0 :=
  (R.cuts _).mpr ⟨f,fun _ _ => rfl⟩

theorem product (f g : V → F) (a : A) :
    R.slope (fun x => f x * g x) a =
      R.slope f a * R.start g a + R.finish f a * R.slope g a := by
  unfold slope start finish diff
  ring

theorem normalized (f : V → F) (c : F) (a : A) :
    R.slope (fun x => f x - c) a = R.slope f a := by
  unfold slope diff
  ring

end Display

theorem display_of_rows [Nonempty E] {l : E → V × V} {r : E → A} {S : Finset E}
    (hg : Represents l r S) (U : Finset A) (occ : ∀ a ∈ U, ∃ e ∈ S, r e = a) :
    ∃ W : Type, ∃ R : Display W A, R.rows = U := by
  let e := fun a => if h : a ∈ U then (occ a h).choose else Classical.arbitrary E
  have he (a) (ha : a ∈ U) : e a ∈ S ∧ r (e a) = a := by
    simp only [e,dite_eq_left ha]
    exact (occ a ha).choose_spec
  have inj : Set.InjOn e (U : Set A) := by
    intro a ha b hb h
    exact (he a ha).2.symm.trans ((congrArg r h).trans (he b hb).2)
  have sub : U.image e ⊆ S := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (he _ ha).1
  let edge := shrink l S (U.image e)
  refine ⟨Quotient (ties l S (U.image e)),⟨U,edge ∘ e,?_⟩,rfl⟩
  intro w
  let L := U.filter (fun a => w a = 1)
  have sum : rowSum U w = ∑ i ∈ L.image e, r i := by
    rw [sum_image (fun a ha b hb h => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 h)]
    rw [sum_filter]
    refine sum_congr rfl fun a ha => ?_
    rw [(he a ha).2]
    rcases binary (w a) with h|h <;> simp [h]
  have eq (a) (ha : a ∈ U) : chi (L.image e) (e a) = w a := by
    have iff : e a ∈ L.image e ↔ w a = 1 := by
      constructor
      · intro h
        obtain ⟨b,hb,h⟩ := mem_image.mp h
        obtain rfl : b = a := inj (mem_filter.mp hb).1 ha h
        exact (mem_filter.mp hb).2
      intro h
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩)
    rcases binary (w a) with h|h <;> simp [chi,iff,h]
  rw [sum, hg.restrict sub _ (image_mono e (filter_subset _ _))]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,fun a ha => (hf (e a) (mem_image_of_mem _ ha)).symm.trans (eq a ha)⟩
  rintro ⟨f,hf⟩
  refine ⟨f,?_⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact (eq a ha).trans (hf a ha).symm

end Reservations.Selection
