import Reservations.PaperCutNear
import Reservations.PaperCutOrder

/-!
# Realization of a list of opposite tests in §13

All present slots, earlier coordinate generators, the retained
marks and the tested upper sums have to occur simultaneously.
A three-edge cut is normalized to vanish at the chosen slot.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J A V : Type} [AddCommGroup A] [Module F A]
    (D : System I J A)

structure Layer (H : Set A) (j : J) (b : Bool) (V : Type) where
  R : Display V A
  slots : ∀ k, D.ht k ≤ D.ht j → ∀ e, D.value k e ∈ R.rows
  sums : ∀ d ∈ D.opposite H j b, D.value j (!b) + d ∈ R.rows
  retain : ∀ k, D.ht j < D.ht k → D.Below (D.ht j) (D.mark k) → D.mark k ∈ R.rows
  generators : ∀ k, D.ht k ≤ D.ht j →
    D.mark k ∈ Submodule.span F {x | x ∈ R.rows ∧ D.Below (D.ht k) x}

namespace Layer
variable {D} {H : Set A} {j : J} {b : Bool} (L : D.Layer H j b V)

def Active (d : A) (f : V → F) : Prop :=
  L.R.Triad (D.test (D.ht j)) (D.value j (!b)) d f ∧ L.R.finish f (D.value j b) = 0

theorem active (d : A) (hd : d ∈ D.opposite H j b) : ∃ f, L.Active d f := by
  obtain ⟨k,e,lt,ed⟩ := hd.1
  have vd := L.sums d hd
  have v := L.slots j le_rfl (!b)
  have low : d ∈ L.R.rows := ed.symm ▸ L.slots k lt.le e
  let w := fun x => atom (D.value j (!b)) x + atom d x + atom (D.value j (!b) + d) x
  have dep : rowSum L.R.rows w = 0 := by
    unfold w
    rw [rowSum_add,rowSum_add,rowSum_atom v,rowSum_atom low,rowSum_atom vd,double_zero]
  obtain ⟨f,hf⟩ := (L.R.cuts w).mp dep
  let c := L.R.finish f (D.value j b)
  refine ⟨fun x => f x - c,⟨v,low,vd,(D.top _ _).2,?_,?_,?_⟩,?_⟩
  · rw [ed]
    exact (D.top k e).1 _ lt
  · rw [ed]
    exact D.slot_neP k e
  · intro x hx
    rw [L.R.normalized]
    exact hf x hx
  · exact sub_self _

theorem early_zero (k : J) (hk : D.ht k < D.ht j) (e : Bool) :
    D.test (D.ht j) (D.value k e) = 0 := (D.top k e).1 _ hk

include L in
theorem covered {d : A} {f : V → F} (k : J) (hk : D.ht k < D.ht j) (e : Bool) :
    D.value k e ∈ L.R.side (D.test (D.ht j)) d f 0 ∨
    D.value k e ∈ L.R.side (D.test (D.ht j)) d f 1 := by
  have side := L.R.member_side (D.test (D.ht j)) d f (L.slots k hk.le e) (early_zero k hk e)
  rcases binary (L.R.finish f (D.value k e)) with h|h
  · exact Or.inl (h ▸ side)
  exact Or.inr (h ▸ side)

def cut {d : A} {f : V → F} (tri : L.Active d f) : D.BridgeCut j d where
  near := L.R.side (D.test (D.ht j)) d f 0
  far := L.R.side (D.test (D.ht j)) d f 1
  mark := by
    rw [←D.partner j b]
    apply tri.1.near_sum (L.slots j le_rfl b) tri.2
    rw [D.partner]
    refine Submodule.span_mono ?_ (L.generators j le_rfl)
    intro a ha
    exact ⟨ha.1,ha.2 _ le_rfl⟩
  cover := fun k hk e => L.covered k hk e
  meet := fun _ hn hf => tri.1.meet hn hf

theorem active_low {d : A} {f : V → F} (tri : L.Active d f)
    {a : A} (ha : a ∈ L.R.rows) (off : D.test (D.ht j) a = 0) :
    a ∈ (L.cut tri).near ∨ a ∈ (L.cut tri).far := by
  have mem := L.R.member_side (D.test (D.ht j)) d f ha off
  rcases binary (L.R.finish f a) with h|h
  · rw [h] at mem
    exact Or.inl mem
  rw [h] at mem
  exact Or.inr mem

end Layer
end Reservations.Selection.System

end

/-!
# Retaining tested sums of two marks in §13

The lower slot partners stay on the same side. A dependence for
the pair uses only earlier coordinates. Its split, tested at the
larger of the two slot heights, gives the assertion directly.
-/
noncomputable section
namespace Reservations.Selection.System.Layer
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A V : Type} [AddCommGroup A] [Module F A]
    {D : System I J A} {H : Set A} {j : J} {b : Bool} (L : D.Layer H j b V)

theorem lower_mark {d : A} (hd : d ∈ D.opposite H j b) {f : V → F}
    (tri : L.Active d f) {k : J} (hk : D.ht k < D.ht j) :
    D.mark k ∈ (L.cut tri).near ∨ D.mark k ∈ (L.cut tri).far := by
  obtain ⟨t,e,_,hdt⟩ := hd.1
  by_cases same : D.ht k = D.ht t
  · have z : t = k := D.inj same.symm
    subst t
    have mem : d ∈ (L.cut tri).near ∧ d ∈ (L.cut tri).far := ⟨tri.1.bridge _,tri.1.bridge _⟩
    rw [←D.partner k e,←hdt]
    rcases L.covered (d:=d) (f:=f) k hk (!e) with h|h
    · exact Or.inl ((L.cut tri).near.add_mem mem.1 h)
    exact Or.inr ((L.cut tri).far.add_mem mem.2 h)
  obtain ⟨w,hw,supp⟩ := span_rowSum (P:=fun x => D.Below (D.ht k) x) (L.generators k hk.le)
  rw [←D.partner k false] at hw
  have eq := tri.1.lower_pair (L.slots k hk.le false) (L.slots k hk.le (!false))
    (early_zero k hk false) (early_zero k hk (!false)) w
    (fun x h => supp _ h _ hk.le) hw
  obtain ⟨s,hs⟩ := eq
  have test (n) (hn : D.ht k ≤ n) : D.test n (L.R.piece f w) = 0 :=
    L.R.piece_off (D.test n) f w (fun x h => supp x h n hn)
  have off : D.test (D.ht k) (s • d) = 0 := by
    rcases lt_or_gt_of_ne same with lt|lt
    · have eq := congrArg (D.test (D.ht t)) hs
      rw [map_add,test _ lt.le,map_add,map_smul,map_smul,(D.top _ _).1 _ lt,
        (D.top _ _).1 _ lt,map_smul,hdt,(D.top _ _).2] at eq
      simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at eq
      rw [←eq,zero_smul,map_zero]
    rw [map_smul,hdt,(D.top t e).1 _ lt,smul_zero]
  rw [←hs,map_add,test _ le_rfl,map_add,map_smul,map_smul,(D.top _ _).2,
    (D.top _ _).2,smul_eq_mul,smul_eq_mul,mul_one,mul_one,zero_add] at off
  have sameSide := (by decide : ∀ x y : F, x+y=0 → x=y) _ _ off
  have a := L.R.member_side (D.test (D.ht j)) d f (L.slots k hk.le false) (early_zero k hk _)
  have a' := L.R.member_side (D.test (D.ht j)) d f (L.slots k hk.le (!false)) (early_zero k hk _)
  rw [sameSide] at a
  have mem := Submodule.add_mem _ a a'
  rw [D.partner] at mem
  rcases binary (L.R.finish f (D.value k (!false))) with z|z
  · rw [z] at mem
    exact Or.inl mem
  rw [z] at mem
  exact Or.inr mem

theorem mark_side {d : A} (hd : d ∈ D.opposite H j b) {f : V → F}
    (tri : L.Active d f) {a : A} (ha : a ∈ D.opposite H j b) {k : J}
    (eq : D.mark j + a = D.mark k) : D.mark k ∈ (L.cut tri).near ∨ D.mark k ∈ (L.cut tri).far := by
  rcases lt_trichotomy (D.ht k) (D.ht j) with lt|same|gt
  · exact L.lower_mark hd tri lt
  · obtain rfl := D.inj same
    obtain ⟨t,e,_,rfl⟩ := ha.1
    exact False.elim (D.slot_neP t e (add_left_cancel (eq.trans (add_zero _).symm)))
  obtain ⟨t,e,lt,rfl⟩ := ha.1
  have low : D.Below (D.ht j) (D.mark k) := by
    rw [←eq]
    exact D.below_add (D.mark_lower j) (fun l h => (D.top _ _).1 l (by omega))
  exact L.active_low tri (L.retain k gt low) (low _ le_rfl)

end Reservations.Selection.System.Layer

end

/-!
# The nearest tests on both sides and survival of marked sums

A certificate now requires only a simultaneous row realization. It
provides the two tests, their reduction for arbitrary lower spans,
and membership whenever the translated test is a mark.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {H : Set A} {j : J} {b : Bool}

def Outward.KeepsMarks (P : D.Outward H j b) : Prop :=
  ∀ a ∈ D.opposite H j b, ∀ k, D.mark j + a = D.mark k → a ∈ P.tests

namespace Layer
variable (L : D.Layer H j b V)

theorem marked_keep (hh : D.Distinct) {a : A} (ha : a ∈ D.opposite H j b)
    {d : A} (hd : d ∈ D.opposite H j b) {f : V → F} (tri : L.Active d f)
    (far : L.R.finish f a = 1) {k : J} (eq : D.mark j + a = D.mark k) : a = d := by
  by_contra bad
  obtain ⟨u,e,lt,hu⟩ := ha.1
  obtain ⟨t,g,_,ht⟩ := hd.1
  have on : a ∈ (L.cut tri).far := by
    have side := L.R.member_side (D.test (D.ht j)) d f
      (show a ∈ L.R.rows by rw [hu]; exact L.slots u lt.le e)
      (by rw [hu]; exact early_zero u lt e)
    rw [far] at side
    exact side
  exact (L.cut tri).forced on (by rw [hu]; exact D.slot_neP _ _) bad (hh.nz j)
    (by rw [ht]; exact hh.sep j t g) (by rw [eq]; exact L.mark_side hd tri ha eq)

variable [Fintype A]
include L in
theorem outward (hh : D.Distinct) : ∃ P : D.Outward H j b, P.KeepsMarks := by
  choose! pot active using L.active
  let direction (d : A) : Bool := decide (L.R.start (pot d) (D.value j (!b)) = 1)
  let zone (t : Bool) := univ.filter (fun d => d ∈ D.opposite H j b ∧ direction d = t)
  have zone_iff (d t) : d ∈ zone t ↔ d ∈ D.opposite H j b ∧ direction d = t := by
    simp only [zone,mem_filter,mem_univ,true_and]
  have near (t : Bool) (h : (zone t).Nonempty) :
      ∃ c ∈ zone t, ∀ d ∈ zone t, d = c ∨ L.R.finish (pot c) d = 1 := by
    apply Display.nearest (p:=D.test (D.ht j)) (v:=D.value j (!b)) _ h pot
    · intro c hc
      exact (active c ((zone_iff c t).mp hc).1).1
    intro c hc d hd
    have eq := ((zone_iff c t).mp hc).2.trans ((zone_iff d t).mp hd).2.symm
    unfold direction at eq
    exact (by decide : ∀ x y : F, decide (x=1) = decide (y=1) → x=y) _ _ eq
  let first (t : Bool) : Option A := if h : (zone t).Nonempty then some (near t h).choose else none
  have test (t d) (ht : first t = some d) : d ∈ D.opposite H j b := by
    unfold first at ht
    split at ht
    next h =>
      obtain rfl := Option.some.inj ht
      exact ((zone_iff _ _).mp (near t h).choose_spec.1).1
    contradiction
  have covers (a : A) (ha : a ∈ D.opposite H j b) :
      ∃ t d, first t = some d ∧ (a = d ∨ L.R.finish (pot d) a = 1) := by
    have act : a ∈ zone (direction a) := (zone_iff _ _).mpr ⟨ha,rfl⟩
    have h : (zone (direction a)).Nonempty := ⟨_,act⟩
    exact ⟨direction a,_,by simp only [first,dite_eq_left h],(near _ h).choose_spec.2 a act⟩
  have farther : ∀ d ∈ D.opposite H j b, ∃ t c, first t = some c ∧
      (d = c ∨ ∃ C : D.BridgeCut j c, d ∈ C.far) := by
    intro d hd
    obtain ⟨t,c,h,r⟩ := covers d hd
    refine ⟨t,c,h,?_⟩
    rcases r with r|r
    · exact Or.inl r
    refine Or.inr ⟨L.cut (active c (test _ _ h)),?_⟩
    obtain ⟨k,e,lt,eq⟩ := hd.1
    have side := L.R.member_side (D.test (D.ht j)) c (pot c)
      (show d ∈ L.R.rows by rw [eq]; exact L.slots k lt.le e)
      (by rw [eq]; exact early_zero k lt e)
    rw [r] at side
    exact side
  let P : D.Outward H j b := ⟨first,test,farther⟩
  refine ⟨P,?_⟩
  intro a ha k eq
  obtain ⟨t,d,ht,h⟩ := covers a ha
  have m : a = d :=
    h.elim id (fun far => L.marked_keep hh ha (test _ _ ht) (active d (test _ _ ht)) far eq)
  exact P.mem.mpr ⟨t,ht.trans (congrArg some m.symm)⟩

end Layer
end Reservations.Selection.System

end
