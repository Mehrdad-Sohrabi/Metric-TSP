import Reservations.PaperDeletionRule

/-!
# The forbidden seven rows after two lower contractions, §13

Any simultaneous display of the seven binary sums modulo lower
projected occurrences would be a cographic representation of the
Fano plane. This gives a reusable test for changing one deletion.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents Occurs remain Present generated_lower independent_mod)
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A V : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def ModAt (d : J → Bool) (k : ℕ) (W : Submodule F A) (x : A) : Prop :=
  ∃ z, D.PresentAt d k z ∧ W.mkQ z = W.mkQ x

theorem actual_mod {d : J → Bool} {k : ℕ} {W : Submodule F A} {x : A}
    (h : D.PresentAt d k x) : D.ModAt d k W x := ⟨x,h,rfl⟩

theorem plus_mod {d : J → Bool} {k : ℕ} {W : Submodule F A} {x y : A}
    (h : D.PresentAt d k (x+y)) (hy : y ∈ W) : D.ModAt d k W x := by
  have zero : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hy
  exact ⟨_,h,by rw [map_add,zero,add_zero]⟩

theorem skip_pair {x y z : A} (nz : z ≠ 0) (nx : z ≠ x) (ny : z ≠ y)
    (nxy : z ≠ x+y) : z ∉ Submodule.span F ({x,y} : Set A) := by
  intro h
  obtain ⟨a,b,t⟩ := Submodule.mem_span_pair.mp h
  rcases binary a with e|e <;> rcases binary b with e'|e' <;>
    simp only [e,e',zero_smul,one_smul,zero_add,add_zero] at t
  · exact nz t.symm
  · exact ny t.symm
  · exact nx t.symm
  exact nxy t.symm

variable [Fintype I]

theorem no_seven {l : I → V × V} (hg : Represents l D.raw univ) {d : J → Bool} {k : ℕ}
    {a b p : A} (hi : D.test k p = 1) (ha : D.test k a = 0) (hb : D.test k b = 0)
    (T : Finset A) (occ : ∀ z ∈ T, z ≠ 0 ∧ D.PresentAt d k z ∧ D.test k z = 0)
    (na : a ∉ Submodule.span F (T : Set A)) (nb : b ∉ Submodule.span F (T : Set A))
    (nab : a+b ∉ Submodule.span F (T : Set A))
    (A₀ : D.ModAt d k (Submodule.span F (T : Set A)) a)
    (B₀ : D.ModAt d k (Submodule.span F (T : Set A)) b)
    (P₀ : D.ModAt d k (Submodule.span F (T : Set A)) p)
    (AB : D.ModAt d k (Submodule.span F (T : Set A)) (a+b))
    (AP : D.ModAt d k (Submodule.span F (T : Set A)) (a+p))
    (BP : D.ModAt d k (Submodule.span F (T : Set A)) (b+p))
    (ABC : D.ModAt d k (Submodule.span F (T : Set A)) (a+b+p)) : False := by
  let W := Submodule.span F (T : Set A)
  let π := D.project d k
  let U := remain D.raw π
  let r : ↥U → A := fun e => π (D.raw e.val)
  have hp : Represents (fun e : ↥U => l e.val) r univ :=
    (hg.project π (D.project_generated d k)).subtype
  have supply (z) (h : z ≠ 0) (hz : D.PresentAt d k z) : Occurs r z := by
    obtain ⟨e,he⟩ := hz
    exact ⟨⟨e,mem_filter.mpr ⟨mem_univ _,fun bad => h (he.symm.trans bad)⟩⟩,he⟩
  have hw : W ≤ LinearMap.ker (D.test k) :=
    Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (occ z hz).2.2)
  have ind := independent_mod (W:=W) (D.test k) hi ha hb hw na nb nab
  have pg := hp.project W.mkQ (generated_lower T
    (fun z hz => supply z (occ z hz).1 (occ z hz).2.1))
  have showrow {x} (h : D.ModAt d k W x) (nz : W.mkQ x ≠ 0) :
      Present (W.mkQ ∘ r) (remain r W.mkQ) (W.mkQ x) := by
    obtain ⟨z,hz,eq⟩ := h
    have hn : W.mkQ z ≠ 0 := fun b => nz (eq.symm.trans b)
    obtain ⟨i,rfl⟩ := supply z (fun b => hn (by rw [b,map_zero])) hz
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩,eq⟩
  have active {z} (h : D.test k z = 1) : W.mkQ z ≠ 0 := by
    intro bad
    exact one_ne_zero (h.symm.trans
      (LinearMap.mem_ker.mp (hw ((Submodule.Quotient.mk_eq_zero W).mp bad))))
  apply pg.not_plane ind (showrow A₀ ind.1) (showrow B₀ ind.2.1) (showrow P₀ (active hi))
  · rw [←map_add]
    exact showrow AB (fun bad => nab ((Submodule.Quotient.mk_eq_zero W).mp bad))
  · rw [←map_add]
    exact showrow AP (active (by rw [map_add,ha,hi,zero_add]))
  · rw [←map_add]
    exact showrow BP (active (by rw [map_add,hb,hi,zero_add]))
  rw [←map_add,←map_add]
  exact showrow ABC (active (by rw [map_add,map_add,ha,hb,hi,zero_add,zero_add]))

end Reservations.Selection.System
