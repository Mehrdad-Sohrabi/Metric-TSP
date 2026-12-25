import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Distributing two allowances per ordinary vertex

An end receiving both allowances is the only preimage of its first
ordinary vertex. Every other ordinary vertex has at most two preimages.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Classical Finset
variable {α : Type*} [DecidableEq α] {S B F E K I : Finset α}

theorem bonus_fibers (g : α → α) (f : α → ℝ) (hb : B ⊆ S)
    (maps : ∀ W ∈ S, g W ∈ F) (nn : ∀ U ∈ F, 0 ≤ f U)
    (pair : ∀ U ∈ F, (S.filter fun W => g W = U).card ≤ 2)
    (single : ∀ W ∈ B, ∀ V ∈ S, g V = g W → V = W) :
    (∑ W ∈ S, f (g W)) + (∑ W ∈ B, f (g W)) ≤ 2*∑ U ∈ F, f U := by
  rw [←sum_fiberwise_of_maps_to (g:=g) maps (fun W => f (g W)),
    ←sum_fiberwise_of_maps_to (g:=g) (fun W hw => maps W (hb hw)) (fun W => f (g W)),
    ←sum_add_distrib,mul_sum]
  refine sum_le_sum fun U hu => ?_
  have eq (L : Finset α) :
      (∑ W ∈ L.filter (fun W => g W = U), f (g W)) =
        ((L.filter (fun W => g W = U)).card:ℝ)*f U := by
    rw [sum_congr rfl (fun W (hw : W ∈ L.filter (fun W => g W = U)) =>
      congrArg f (mem_filter.mp hw).2),sum_const,nsmul_eq_mul]
  rw [eq S,eq B,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (nn U hu)
  suffices (S.filter fun W => g W = U).card + (B.filter fun W => g W = U).card ≤ 2 by
    exact_mod_cast this
  rcases (B.filter fun W => g W = U).eq_empty_or_nonempty with clear|⟨W,hw⟩
  · rw [clear,card_empty,Nat.add_zero]
    exact pair U hu
  obtain ⟨wb,wu⟩ := mem_filter.mp hw
  have one : (S.filter fun V => g V = U).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    have only (V) (hv : V ∈ S.filter fun Z => g Z = U) : V = W :=
      single W wb V (mem_filter.mp hv).1 ((mem_filter.mp hv).2.trans wu.symm)
    exact (only X hx).trans (only Y hy).symm
  have sub : (B.filter fun W => g W = U) ⊆ (S.filter fun W => g W = U) :=
    fun _ hw => mem_filter.mpr ⟨hb (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  exact Nat.add_le_add one ((card_le_card sub).trans one)

theorem unassigned_count (g : α → α) (inj : Set.InjOn g (↑K : Set α))
    (maps : ∀ U ∈ K, g U ∈ F) (sub : E ⊆ F) :
    (E \ (E ∩ (K \ I).image g)).card + K.card ≤ F.card + (K ∩ I).card := by
  let D := (K \ I).image g
  have di : Disjoint (E \ (E ∩ D)) D :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hy⟩)
  have u : (E \ (E ∩ D)) ∪ D ⊆ F :=
    union_subset (sdiff_subset.trans sub) (image_subset_iff.mpr fun U hu => maps U (mem_sdiff.mp hu).1)
  have h := card_le_card u
  have c : D.card = (K \ I).card :=
    card_image_of_injOn (fun _ hu _ hv eq => inj (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 eq)
  rw [card_union_of_disjoint di,c] at h
  change (E \ (E ∩ D)).card + K.card ≤ _
  have old := card_sdiff_add_card_inter K I
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.bonus_fibers
#print axioms Reservations.Bands.Region.Schedule.unassigned_count
