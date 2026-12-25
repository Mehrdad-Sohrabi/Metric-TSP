import CloudCoverCanonicalProjection
import Reservations.PaperProjectionCore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Linear certificate for the separating subspaces

An endomorphism sends a near row to zero modulo the proposed bridge,
and a far row to itself modulo the bridge. The converse takes the two
inverse images. This avoids enumerating arbitrary subspaces.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500

variable {A : Type} [AddCommGroup A] [Module F A]
    {I J : Type} {D : System I J A} {j : J} {c d : A}

def Side (M : A →ₗ[F] A) (c : A) (b : F) (x : A) :=
  ∃ t : F, M x = b • x + t • c

def DividesAt (D : System I J A) (j : J) (c d : A) : Prop :=
  ∃ M : A →ₗ[F] A, Side M c 0 (D.mark j) ∧ Side M c 1 d ∧
    ∀ k, D.ht k < D.ht j → ∀ b, ∃ s, Side M c s (D.value k b)

def halfSpace (M : A →ₗ[F] A) (c : A) (b : F) : Submodule F A where
  carrier := {x | Side M c b x}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s+t,by rw [map_add,hs,ht,smul_add,add_smul,add_add_add_comm]⟩
  smul_mem' := by
    rintro r x ⟨s,hs⟩
    exact ⟨r*s,by rw [map_smul,hs,smul_add,smul_comm r b,mul_smul]⟩

theorem DividesAt.cut (h : DividesAt D j c d) :
    ∃ C : D.BridgeCut j c, d ∈ C.far := by
  obtain ⟨M,hm,hd,hs⟩ := h
  refine ⟨⟨halfSpace M c 0,halfSpace M c 1,hm,?_,?_⟩,hd⟩
  · intro k hk e
    obtain ⟨s,ok⟩ := hs k hk e
    rcases binary s with rfl|rfl
    · exact .inl ok
    exact .inr ok
  rintro a ⟨s,hs⟩ ⟨t,ht⟩
  rw [zero_smul,zero_add] at hs
  rw [one_smul,hs] at ht
  have eq : a = (s+t) • c := by
    rw [add_smul,ht,add_assoc,double_zero,add_zero]
  rcases binary (s+t) with h|h
  · exact .inl (by rw [eq,h,zero_smul])
  exact .inr (by rw [eq,h,one_smul])

theorem section_exists {B : Type} [AddCommGroup B] [Module F B]
    (f : B →ₗ[F] A) : ∃ g : A →ₗ[F] B, ∀ x, f (g (f x)) = f x := by
  obtain ⟨h,hh⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := h.exists_extend
  refine ⟨g,fun x => ?_⟩
  have eq := DFunLike.congr_fun hg (f.rangeRestrict x)
  change g (f x) = h (f.rangeRestrict x) at eq
  rw [eq]
  exact congrArg Subtype.val (DFunLike.congr_fun hh (f.rangeRestrict x))

theorem sides_of_cut (C : D.BridgeCut j c) :
    ∃ M : A →ₗ[F] A, (∀ x ∈ C.near, Side M c 0 x) ∧ (∀ x ∈ C.far, Side M c 1 x) := by
  let f := C.near.subtype.coprod C.far.subtype
  obtain ⟨g,hg⟩ := section_exists f
  let M := C.far.subtype.comp ((LinearMap.snd F C.near C.far).comp g)
  have mem (x : A) : M x ∈ C.far := (g x).2.property
  have decomp (x : A) (h : x ∈ C.near ⊔ C.far) : x + M x ∈ C.near := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    have E := hg (⟨a,ha⟩,⟨b,hb⟩)
    change ((g (a+b)).1 : A) + M (a+b) = a+b at E
    have z : a+b + M (a+b) = ((g (a+b)).1 : A) := by
      calc
        _ = (((g (a+b)).1 : A) + M (a+b)) + M (a+b) := congrArg (· + M (a+b)) E.symm
        _ = _ := by rw [add_assoc,double_zero,add_zero]
    rw [z]
    exact (g (a+b)).1.property
  refine ⟨M,?_,?_⟩
  · intro x hx
    have hh := C.near.add_mem hx (decomp x ((le_sup_left : C.near ≤ C.near ⊔ C.far) hx))
    rw [← add_assoc,double_zero,zero_add] at hh
    rcases C.meet _ hh (mem x) with eq|eq
    · exact ⟨0,by simp [eq]⟩
    exact ⟨1,by simp [eq]⟩
  intro x hx
  have hh := C.far.add_mem hx (mem x)
  have e : M x = x + (x + M x) := by rw [← add_assoc,double_zero,zero_add]
  rcases C.meet _ (decomp x ((le_sup_right : C.far ≤ C.near ⊔ C.far) hx)) hh with eq|eq
  · exact ⟨0,by rw [one_smul,zero_smul,← eq]; exact e⟩
  exact ⟨1,by rw [one_smul,one_smul,← eq]; exact e⟩

theorem divides_iff : DividesAt D j c d ↔ ∃ C : D.BridgeCut j c, d ∈ C.far := by
  refine ⟨DividesAt.cut,?_⟩
  rintro ⟨C,hd⟩
  obtain ⟨M,left,right⟩ := sides_of_cut C
  refine ⟨M,left _ C.mark,right _ hd,?_⟩
  intro k hk b
  rcases C.cover k hk b with a|a
  · exact ⟨0,left _ a⟩
  exact ⟨1,right _ a⟩

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.divides_iff
