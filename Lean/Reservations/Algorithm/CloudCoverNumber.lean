import CloudCoverRanks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A positional numbering exists for a list in any order, even
when distinct source rows have identical printed values. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical Flex
set_option maxHeartbeats 1400000
set_option maxRecDepth 8400
variable {α β γ : Type} [Fintype α] [Fintype β] {A : List γ}

def Lists (A : List γ) (f : α → γ) : Prop :=
  A.Perm ((univ : Finset α).toList.map f)

theorem lists_of_nodup {f : α → γ} (nd : A.Nodup) (inj : Function.Injective f)
    (mem : ∀ t, t ∈ A ↔ ∃ i, f i = t) : Lists A f := by
  rw [Lists,List.perm_ext_iff_of_nodup nd ((Finset.nodup_toList univ).map inj)]
  intro k
  simp only [mem,List.mem_map,mem_toList,mem_univ,true_and]

theorem lists_range (a : α ≃ Fin A.length) : Lists (List.range A.length) (fun i => (a i).val) := by
  apply lists_of_nodup List.nodup_range (fun _ _ e => a.injective (Fin.ext e))
  intro k
  rw [List.mem_range]
  constructor
  · intro hk
    exact ⟨a.symm ⟨k,hk⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (a i).isLt

theorem Lists.map {δ : Type} {f : α → γ} (h : Lists A f) (g : γ → δ) :
    Lists (A.map g) (fun i => g (f i)) := by
  unfold Lists at *
  simpa only [List.map_map,Function.comp_def] using h.map g

theorem Lists.number {f : α → γ} (h : Lists A f) (z : γ) :
    ∃ a : α ≃ Fin A.length, ∀ i, A.getD (a i).val z = f i := by
  unfold Lists at h
  have tr : Relation.Comp (· = List.map f ·) List.Perm A (univ : Finset α).toList := by
    rw [List.eq_map_comp_perm]
    exact h
  obtain ⟨L,rfl,perm⟩ := tr
  have mem (i : α) : i ∈ L := perm.mem_iff.mpr (by simp)
  have ht (i : α) := List.idxOf_lt_length_of_mem (mem i)
  let b : α → Fin (L.map f).length := fun i => ⟨L.idxOf i,by simpa using ht i⟩
  have bi : Function.Injective b := by
    intro i j h
    have he : L.idxOf i = L.idxOf j := congrArg Fin.val h
    have h₁ := List.getElem_idxOf (ht i)
    have h₂ := congrArg L.get (show (⟨_,ht i⟩ : Fin L.length) = ⟨_,ht j⟩ from Fin.ext he)
    exact h₁.symm.trans (h₂.trans (List.getElem_idxOf (ht j)))
  have count : Fintype.card α = Fintype.card (Fin (L.map f).length) := by
    rw [Fintype.card_fin,List.length_map,perm.length_eq,length_toList,card_univ]
  let a := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨bi,count⟩)
  refine ⟨a,fun i => ?_⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (a i).isLt,Option.getD_some,
    List.getElem_map]
  exact congrArg f (List.getElem_idxOf (ht i))

theorem sum_lists {f : α ⊕ β → γ} {B : List γ}
    (l : Lists A (fun i => f (.inl i))) (r : Lists B (fun i => f (.inr i))) :
    Lists (A ++ B) f := by
  let L := (univ : Finset α).toList.map (@Sum.inl α β)
  let R := (univ : Finset β).toList.map (@Sum.inr α β)
  have nd : (L ++ R).Nodup := by
    rw [List.nodup_append]
    refine ⟨(Finset.nodup_toList univ).map Sum.inl_injective,
      (Finset.nodup_toList univ).map Sum.inr_injective,?_⟩
    intro u hm v hr e
    subst v
    cases u <;> simp [L,R] at hm hr
  have hp : (L ++ R).Perm (univ : Finset (α ⊕ β)).toList := by
    rw [List.perm_ext_iff_of_nodup nd (Finset.nodup_toList _)]
    intro u
    cases u <;> simp [L,R]
  unfold Lists at *
  apply (l.append r).trans
  simpa only [L,R,List.map_append,List.map_map,Function.comp_def] using hp.map f

def plainPair {n : ℕ} (e : Fin n × Fin n) := (e.1.val,e.2.val)

theorem plainPair_inj (n : ℕ) : Function.Injective (plainPair (n:=n)) :=
  fun _ _ e => Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

theorem indices_nodup (n : ℕ) : (indices n).Nodup :=
  List.nodup_range.product List.nodup_range

theorem lists_indices (n : ℕ) : Lists (indices n) (plainPair (n:=n)) := by
  apply lists_of_nodup (indices_nodup n) (plainPair_inj n)
  intro t
  rw [indices_iff]
  constructor
  · exact fun h => ⟨(⟨_,h.1⟩,⟨_,h.2⟩),rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.1.isLt,i.2.isLt⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Lists.number
#print axioms Reservations.Paper.DirectedLP.lists_indices
