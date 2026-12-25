import Reservations.Children
import Reservations.Cubic
import Reservations.PanelLaw

/-!
# Local form of the §13 cographic projection

This specialization of PaperDescending, PaperForbidden and PaperChangedRow
keeps the isolated-owner calculation independent of the second comparison.
It uses only the signed mask, the slot data and the cographic hypothesis.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents Occurs remain Present generated_lower independent_mod)
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A V : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem iso_top_add_belowP {n : ℕ} {u v : A} (hu : D.Top n u) (hv : D.Below n v) :
    D.Top n (u + v) := by
  constructor
  · intro l hl
    rw [map_add, hu.1 l hl, hv l (by omega), add_zero]
  · rw [map_add, hu.2, hv n le_rfl, add_zero]


def iso_clearAt (del : J → Bool) (t : ℕ) : A →ₗ[F] A :=
  match D.owner t with
  | none => LinearMap.id
  | some j => LinearMap.id - (D.test t).smulRight (D.value j (del j))

def iso_descendTo (del : J → Bool) (k : ℕ) : ℕ → (A →ₗ[F] A)
  | 0 => LinearMap.id
  | t+1 => if k < t then (iso_descendTo del k t).comp (D.iso_clearAt del t)
    else iso_descendTo del k t

def iso_project (del : J → Bool) (k : ℕ) := D.iso_descendTo del k D.n

theorem iso_clearAt_fix (d : J → Bool) {t : ℕ} {a : A} (off : D.test t a = 0) :
    D.iso_clearAt d t a = a := by
  unfold iso_clearAt
  split <;> simp [off]

theorem iso_clearAt_pivot (d : J → Bool) (j : J) :
    D.iso_clearAt d (D.ht j) (D.value j (d j)) = 0 := by
  rw [iso_clearAt,(D.owner_eq _ _).mpr rfl]
  simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    (D.top j (d j)).2,one_smul,sub_self]

theorem iso_project_fix (d : J → Bool) {k : ℕ} {a : A} (low : D.Below (k+1) a) :
    D.iso_project d k a = a := by
  suffices ∀ t, D.iso_descendTo d k t a = a from this _
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iso_descendTo]
    split
    next h => rw [LinearMap.comp_apply,D.iso_clearAt_fix d (low _ h),ih]
    exact ih

theorem iso_project_kill (d : J → Bool) {k : ℕ} {j : J} (lt : k < D.ht j) :
    D.iso_project d k (D.value j (d j)) = 0 := by
  suffices ∀ t, D.ht j < t → D.iso_descendTo d k t (D.value j (d j)) = 0 from this _ (D.bound j)
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro h
    rw [iso_descendTo,ite_eq_left (show k < t by omega),LinearMap.comp_apply]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst t
      rw [D.iso_clearAt_pivot,map_zero]
    rw [D.iso_clearAt_fix d ((D.top _ _).1 _ e)]
    exact ih e

theorem iso_project_factor {B : Type} [AddCommGroup B] [Module F B] (d : J → Bool) (k : ℕ)
    (f : A →ₗ[F] B) (kill : ∀ j, k < D.ht j → f (D.value j (d j)) = 0) (a : A) :
    f (D.iso_project d k a) = f a := by
  suffices ∀ t x, f (D.iso_descendTo d k t x) = f x from this _ a
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    rw [iso_descendTo]
    split
    next lt =>
      rw [LinearMap.comp_apply,ih,iso_clearAt]
      cases e : D.owner t with
      | none => rfl
      | some j =>
        have hj := (D.owner_eq _ _).mp e
        simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,map_sub,
          map_smul,kill j (lt.trans_eq hj.symm),smul_zero,sub_zero]
    exact ih _

theorem iso_project_generated (d : J → Bool) (k : ℕ) : Generated D.raw (D.iso_project d k) := by
  let W := Submodule.span F {a | ∃ e, D.raw e = a ∧ D.iso_project d k (D.raw e) = 0}
  intro a ha
  have eq := D.iso_project_factor d k W.mkQ (fun j lt => (Submodule.Quotient.mk_eq_zero W).mpr
    (Submodule.subset_span ⟨D.slot j (d j),rfl,D.iso_project_kill d lt⟩)) a
  rw [LinearMap.mem_ker.mp ha,map_zero] at eq
  exact (Submodule.Quotient.mk_eq_zero W).mp eq.symm

theorem iso_project_mark (d : J → Bool) {k : ℕ} {j : J} (lt : k < D.ht j) :
    D.iso_project d k (D.value j (!(d j))) = D.iso_project d k (D.mark j) := by
  rw [← D.partner j (d j),map_add,D.iso_project_kill d lt,zero_add]

def IsoPresentAt (d : J → Bool) (k : ℕ) (a : A) := ∃ e, D.iso_project d k (D.raw e) = a

theorem iso_slot_present (d : J → Bool) {k : ℕ} {j : J} (le : D.ht j ≤ k) (b : Bool) :
    D.IsoPresentAt d k (D.value j b) :=
  ⟨D.slot j b,D.iso_project_fix d (fun l h => (D.top _ _).1 l (by omega))⟩

theorem iso_mark_present (d : J → Bool) {k : ℕ} {j : J} (lt : k < D.ht j)
    (low : D.Below (k+1) (D.mark j)) : D.IsoPresentAt d k (D.mark j) :=
  ⟨D.slot j (!(d j)),(D.iso_project_mark d lt).trans (D.iso_project_fix d low)⟩


def IsoLowSlot (k : ℕ) (a : A) : Prop := ∃ j e, D.ht j < k ∧ a = D.value j e

namespace IsoLowSlot
variable {D} {k : ℕ} {a b c : A} (h : D.IsoLowSlot k a)
include h

theorem nz : a ≠ 0 := by
  obtain ⟨j,e,_,rfl⟩ := h
  exact D.value_nonzero _ _

theorem off : D.test k a = 0 := by
  obtain ⟨j,e,lt,rfl⟩ := h
  exact (D.top j e).1 _ lt

theorem before {l : ℕ} (le : k ≤ l) : D.IsoLowSlot l a := by
  obtain ⟨j,e,lt,rfl⟩ := h
  exact ⟨j,e,lt.trans_le le,rfl⟩

theorem present (d : J → Bool) : D.IsoPresentAt d k a := by
  obtain ⟨j,e,lt,rfl⟩ := h
  exact D.iso_slot_present d lt.le e

theorem no_sum (hh : D.Distinct) (hb : D.IsoLowSlot k b) (hc : D.IsoLowSlot k c) :
    a ≠ b+c := by
  obtain ⟨j,e,_,rfl⟩ := h
  obtain ⟨l,f,_,rfl⟩ := hb
  obtain ⟨m,g,_,rfl⟩ := hc
  by_cases ne : D.ht l = D.ht m
  · obtain rfl := D.inj ne
    by_cases same : g = f
    · rw [same,double_zero]
      exact D.value_nonzero _ _
    have opp : g = !f := by cases g <;> cases f <;> simp_all
    rw [opp,D.partner]
    exact (hh.sep _ _ _).symm
  exact (D.represented_nonslot hh (D.repr_pair ne f g) j e).symm

end IsoLowSlot

def IsoModAt (d : J → Bool) (k : ℕ) (W : Submodule F A) (x : A) : Prop :=
  ∃ z, D.IsoPresentAt d k z ∧ W.mkQ z = W.mkQ x

theorem iso_actual_mod {d : J → Bool} {k : ℕ} {W : Submodule F A} {x : A}
    (h : D.IsoPresentAt d k x) : D.IsoModAt d k W x := ⟨x,h,rfl⟩

theorem iso_plus_mod {d : J → Bool} {k : ℕ} {W : Submodule F A} {x y : A}
    (h : D.IsoPresentAt d k (x+y)) (hy : y ∈ W) : D.IsoModAt d k W x := by
  have zero : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hy
  exact ⟨_,h,by rw [map_add,zero,add_zero]⟩

theorem iso_skip_pair {x y z : A} (nz : z ≠ 0) (nx : z ≠ x) (ny : z ≠ y)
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

theorem iso_no_seven {l : I → V × V} (hg : Represents l D.raw univ) {d : J → Bool} {k : ℕ}
    {a b p : A} (hi : D.test k p = 1) (ha : D.test k a = 0) (hb : D.test k b = 0)
    (T : Finset A) (occ : ∀ z ∈ T, z ≠ 0 ∧ D.IsoPresentAt d k z ∧ D.test k z = 0)
    (na : a ∉ Submodule.span F (T : Set A)) (nb : b ∉ Submodule.span F (T : Set A))
    (nab : a+b ∉ Submodule.span F (T : Set A))
    (A₀ : D.IsoModAt d k (Submodule.span F (T : Set A)) a)
    (B₀ : D.IsoModAt d k (Submodule.span F (T : Set A)) b)
    (P₀ : D.IsoModAt d k (Submodule.span F (T : Set A)) p)
    (AB : D.IsoModAt d k (Submodule.span F (T : Set A)) (a+b))
    (AP : D.IsoModAt d k (Submodule.span F (T : Set A)) (a+p))
    (BP : D.IsoModAt d k (Submodule.span F (T : Set A)) (b+p))
    (ABC : D.IsoModAt d k (Submodule.span F (T : Set A)) (a+b+p)) : False := by
  let W := Submodule.span F (T : Set A)
  let π := D.iso_project d k
  let U := remain D.raw π
  let r : ↥U → A := fun e => π (D.raw e.val)
  have hp : Represents (fun e : ↥U => l e.val) r univ :=
    (hg.project π (D.iso_project_generated d k)).subtype
  have supply (z) (h : z ≠ 0) (hz : D.IsoPresentAt d k z) : Occurs r z := by
    obtain ⟨e,he⟩ := hz
    exact ⟨⟨e,mem_filter.mpr ⟨mem_univ _,fun bad => h (he.symm.trans bad)⟩⟩,he⟩
  have hw : W ≤ LinearMap.ker (D.test k) :=
    Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (occ z hz).2.2)
  have ind := independent_mod (W:=W) (D.test k) hi ha hb hw na nb nab
  have pg := hp.project W.mkQ (generated_lower T
    (fun z hz => supply z (occ z hz).1 (occ z hz).2.1))
  have showrow {x} (h : D.IsoModAt d k W x) (nz : W.mkQ x ≠ 0) :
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
