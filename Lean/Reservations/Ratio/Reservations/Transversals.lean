import Reservations.SelectionGraph
import Reservations.CoverPotential

/-!
# Transversals and dependent slot sets

Every choice of a primary in each group is a connected tree on the
original cities. A cut meeting a group must contain a whole group.
This also treats the ordinary nonslot allowed in Section 13.
-/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 250000

variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)

def chosenPair (take : I → Bool) (i : I) : Fin n × Fin n :=
  if take i then A.r i else A.l i

theorem transversal (span : Spans G Set.univ) (take : I → Bool) :
    Connected (A.chosenPair take) := by
  intro f hf u v
  have h (i : I) : f (A.l i).1 = f (A.l i).2 ∨ f (A.r i).1 = f (A.r i).2 := by
    specialize hf i
    cases hi : take i with
    | true => exact .inr (by simpa [chosenPair,hi] using hf)
    | false => exact .inl (by simpa [chosenPair,hi] using hf)
  exact A.constant span f h u (Set.mem_univ _) v (Set.mem_univ _)

theorem transversal_cuts [Fintype I] (span : Spans G Set.univ)
    (size : Fintype.card I + 1 = n) (take : I → Bool) :
    ∀ i, ∃ f : Fin n → F, diff f (A.chosenPair take i) = 1 ∧
      ∀ k, k ≠ i → diff f (A.chosenPair take k) = 0 := by
  obtain ⟨f,h⟩ := cuts (A.transversal span take) (by simp [size]) A.head
  intro i
  exact ⟨f i,by simp [h],fun k hk => by simp [h,hk]⟩

variable {s : Sides (I := I) (n := n)}

#print axioms transversal_cuts
theorem root_group (span : Spans G Set.univ) (cut : A.Elementary s) (i : I) :
    raw s A.basis.chord (.inl none) (.inl i) = 0 := by
  let f := fun v : Fin n => s none v.castSucc
  have same (k : I) : f (A.l k).1 = f (A.l k).2 :=
    sub_eq_zero.mp ((cut none (some k)).trans (ite_eq_right nofun))
  exact sub_eq_zero.mpr (A.constant span f (fun k => .inl (same k))
    (A.r i).1 (Set.mem_univ _) (A.r i).2 (Set.mem_univ _))

variable [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis s idx)

#print axioms root_group
theorem whole_group (span : Spans G Set.univ) (cut : A.Elementary s)
    (T : Finset (Option I ⊕ A.Chord)) (dep : ∑ a ∈ T, o.system.raw a = 0)
    (hit : ∃ i, .inl (some i) ∈ T ∨ .inr (.inl i) ∈ T) :
    ∃ i, .inl (some i) ∈ T ∧ .inr (.inl i) ∈ T := by
  have repr : Represents (labels A.basis.tree A.basis.chord) o.system.raw univ := by
    apply represents
    convert A.system_cographic o span cut using 1
  obtain ⟨pot,hp⟩ := (repr T (subset_univ _)).mp dep
  have h e := hp e (mem_univ _)
  by_contra bad
  let f := fun v : Fin n => pot v.castSucc
  have good (i : I) : f (A.l i).1 = f (A.l i).2 ∨ f (A.r i).1 = f (A.r i).2 := by
    by_cases hl : Sum.inl (some i) ∈ T
    · have hr : Sum.inr (.inl i) ∉ T := fun hr => bad ⟨i,hl,hr⟩
      exact .inr (sub_eq_zero.mp ((h (.inr (.inl i))).symm.trans (by simp [chi,hr])))
    · exact .inl (sub_eq_zero.mp ((h (.inl (some i))).symm.trans (by simp [chi,hl])))
  have eq (u v : Fin n) := A.constant span f good u (Set.mem_univ _) v (Set.mem_univ _)
  obtain ⟨i,hl|hr⟩ := hit
  · have zero : chi T (.inl (some i)) = 0 :=
      (h _).trans (sub_eq_zero.mpr (eq (A.l i).1 (A.l i).2))
    simp [chi,hl] at zero
  · have zero : chi T (.inr (.inl i)) = 0 :=
      (h _).trans (sub_eq_zero.mpr (eq (A.r i).1 (A.r i).2))
    simp [chi,hr] at zero


#print axioms whole_group
def SlotMember (z : Option I ⊕ A.Chord) : Prop :=
  ∃ j, z = o.system.p j ∨ z = o.system.v j

theorem slot_pair (span : Spans G Set.univ) (cut : A.Elementary s)
    (T : Finset (Option I ⊕ A.Chord)) (dep : ∑ a ∈ T, o.system.raw a = 0)
    (has : ∃ z ∈ T, A.SlotMember o z)
    (one : ∀ z ∈ T, ∀ y ∈ T, ¬A.SlotMember o z → ¬A.SlotMember o y → z = y) :
    ∃ j, o.system.p j ∈ T ∧ o.system.v j ∈ T := by
  obtain ⟨z,hz,j,hj⟩ := has
  have hit : ∃ i, .inl (some i) ∈ T ∨ .inr (.inl i) ∈ T := by
    refine ⟨owner _ _ j,?_⟩
    rcases hj with rfl|rfl
    · exact .inl hz
    · exact .inr hz
  obtain ⟨i,hi,hk⟩ := A.whole_group o span cut T dep hit
  by_cases h : A.SlotMember o (.inl (some i))
  · obtain ⟨l,he|he⟩ := h
    · have eq : i = owner _ _ l := Option.some.inj (Sum.inl.inj he)
      subst i
      exact ⟨l,hi,hk⟩
    · contradiction
  have v : A.SlotMember o (.inr (.inl i)) :=
    by_contra fun hn => Sum.inl_ne_inr (one _ hi _ hk h hn)
  obtain ⟨l,he|he⟩ := v
  · contradiction
  · have eq : i = owner _ _ l := Sum.inl.inj (Sum.inr.inj he)
    subst i
    exact ⟨l,hi,hk⟩

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.slot_pair
