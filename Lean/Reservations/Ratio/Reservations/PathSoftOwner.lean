import Reservations.PathSoftInward

/-!
# Section 6.3, one charge per doubly selected soft edge

An arbitrary index breaks ties between two inward ends. Every
non-tree chord between selected witnesses has exactly one excluded
direction. A witness is designated at most once. All original
successor adjacencies remain available.
-/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3700000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W F : Finset V} {u v w p q s t o : V} {f : V → Y}
    {M : V → V → Prop} {P Q : V → V}

variable [Fintype V]

theorem inward_unique (ht : Target G J P u t) (hv : Target G J P u v)
    (it : Inward H (Target G J P) u t) (iv : Inward H (Target G J P) u v)
    (hc : connectedOn H J) (hu : u ∈ J) : t = v := by
  by_contra ne
  have claim {a b} (ha : Target G J P u a) (hb : Target G J P u b)
      (iab : Inward H (Target G J P) u a) (ne : a ≠ b) : ¬Avoid H b u a := by
    intro hr
    obtain ⟨D,hd,hu,ha',hc'⟩ := reachable_set
      (mem_erase.mpr ⟨hb.2.1.ne,mem_univ _⟩) (mem_erase.mpr ⟨ne,mem_univ _⟩) hr
    exact (mem_erase.mp (hd (iab b hb D hc' hu ha'))).1 rfl
  exact (one_first hc hu ht.1 ne).elim (claim ht hv it ne) (claim hv ht iv (Ne.symm ne))

def Own (G H : SimpleGraph V) (J W : Finset V) (P : V → V) (u t : V) :=
  t ∈ W ∧ Target G J P u t ∧ Inward H (Target G J P) u t ∧
    (¬Inward H (Target G J P) t u ∨ Fintype.equivFin V u < Fintype.equivFin V t)

def Admit (G H : SimpleGraph V) (J W : Finset V) (P : V → V) (u t : V) :=
  Target G J P u t ∧ ¬Own G H J W P u t

theorem once (hc : connectedOn H J) (hu : u ∈ J)
    (ht : Own G H J W P u t) (hv : Own G H J W P u v) : t = v :=
  inward_unique ht.2.1 hv.2.1 ht.2.2.1 hv.2.2.1 hc hu

omit [DecidableEq V] in
theorem exclusive (ht : Own G H J W P u t) (hu : Own G H J W P t u) : False :=
  lt_asymm (ht.2.2.2.resolve_left (not_not.mpr hu.2.2.1))
    (hu.2.2.2.resolve_left (not_not.mpr ht.2.2.1))

omit [Fintype V] in
theorem reciprocal (hc : connectedOn H J) (c : Candidates G H J W P Q)
    (sp : Sparse H W) (hu : u ∈ W) (ht : t ∈ W) (ut : G.Adj u t) :
    Target G J P u t :=
  ⟨c.sub ht,ut,fun he => sp _ hu _ ht (he.symm ▸ (c.interior u hu).flip.matched hc)⟩

theorem owner (h : Biconnected G J) (le : H ≤ G)
    (hc : connectedOn H J) (hf : H.IsAcyclic)
    (c : Candidates G H J W P Q) (sp : Sparse H W) (hu : u ∈ W) (ht : t ∈ W)
    (ut : G.Adj u t) : Own G H J W P u t ∨ Own G H J W P t u := by
  have pu := reciprocal hc c sp hu ht ut
  have pt := reciprocal hc c sp ht hu ut.symm
  have hi := one_inward h le hc hf c hu ht pu pt
  by_cases hl : Inward H (Target G J P) u t
  · by_cases hr : Inward H (Target G J P) t u
    · rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne ut.ne) with hi|hi
      · exact .inl ⟨ht,pu,hl,.inr hi⟩
      exact .inr ⟨hu,pt,hr,.inr hi⟩
    exact .inl ⟨ht,pu,hl,.inl hr⟩
  exact .inr ⟨hu,pt,hi.resolve_left hl,.inl hl⟩

theorem alignment (h : Biconnected G J) (le : H ≤ G)
    (hc : connectedOn H J) (hf : H.IsAcyclic)
    (c : Candidates G H J W P Q) (sp : Sparse H W) :
    Aligned H W (Admit G H J W P) := by
  intro u hu t ht ut v tv
  have own := (owner h le hc hf c sp hu ht ut.1.2.1).resolve_left ut.2
  exact ⟨fun he => tv.2 (he.symm ▸ own),
    fun B hb hu ht => own.2.2.1 _ tv.1 B hb ht hu⟩

theorem next (hc : connectedOn H J) (c : Candidates G H J W P Q)
    (sp : Sparse H W) (hu : u ∈ W) : Admit G H J W P u (Q u) := by
  have d := c.interior _ hu
  exact ⟨⟨(mem_erase.mp d.right.1).2,d.right.2,d.different.symm⟩,
    fun he => sp _ hu _ he.1 (d.matched hc)⟩

omit [DecidableEq V] [Fintype V] in
theorem Aligned.sub (safe : Aligned H W M) {N : V → V → Prop}
    (h : ∀ w ∈ W, ∀ t, N w t → M w t) : Aligned H W N :=
  fun u hu t ht ut v tv => safe u hu t ht (h u hu t ut) v (h t ht v tv)

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.owner
#print axioms Reservations.Bands.Residual.Soft.once
#print axioms Reservations.Bands.Residual.Soft.alignment
