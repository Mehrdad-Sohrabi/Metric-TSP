import Reservations.First
import Reservations.RowProperties

/-!
# The signed price-vector target on the purchased occurrence system

A zero-cost twin link is included as an ordinary row before contraction,
even when that row coincides with a mark. Representing the entire family
first makes the sign and support conditions descend to the actual labels.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 750000

variable {I J V : Type} (B : Basis V I J) (s : Option I → V → F)

/-- The full ordinary family, including all the extra chords and the
tree edge at the extra city. Repeated entries have no effect. -/
def allRows : Rows I (Option I ⊕ J) (J → F) where
  mark := groupSum B s
  left := primaryRow B s
  right := partnerRow B s
  extra := raw s B.chord

theorem ordinary_all (a : J → F) :
    (allRows B s).Ordinary a ↔ ∃ e, raw s B.chord e = a := by
  constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩|⟨e,rfl⟩)
    · exact ⟨.inl (some i),rfl⟩
    · exact ⟨.inr (B.partner i),rfl⟩
    · exact ⟨e,rfl⟩
  · exact fun h => .inr (.inr h)

theorem extra_column : (Extra.column (T := J)) = (column (J := J)) := by
  funext i r
  rcases Parity.binary (r i) with h|h <;> simp [Extra.column,column,asBool,h]

theorem top_bounded [Fintype J] {idx : J → ℕ} (o : Order B s idx)
    {a : J → F} {k : ℕ} (h : o.system.Top k a) : k < o.system.n := by
  by_cases he : ∃ j, idx j = k
  · obtain ⟨j,rfl⟩ := he
    exact Nat.lt_succ_of_le (le_sup (mem_univ _))
  · have hh : testAt idx k a = 1 := h.2
    simp [testAt,he] at hh

namespace Physical
variable {n : ℕ} {K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem enumerates (span : Spans G Set.univ) (cut : A.Elementary f) :
    o.system.Enumerates (allRows A.basis f) := by
  constructor
  · intro a nz ho
    obtain ⟨e,rfl⟩ := (ordinary_all _ _ a).mp ho
    obtain ⟨k,hk⟩ := o.coordinates _ nz
    cases he : o.system.owner k with
    | none => exact .inl ⟨e,rfl,k,top_bounded _ _ o hk,hk,he⟩
    | some j =>
      obtain rfl := (o.system.owner_eq k j).mp he
      obtain ⟨b,hb⟩ := A.marked_top o span cut (a := e) hk
      exact .inr ⟨j,b,congrArg o.system.raw hb.symm⟩
  · intro i _ ho
    let a := (allRows A.basis f).mark i
    have out : ∀ e, raw f A.basis.chord e ≠ a :=
      fun e h => ho ((ordinary_all _ _ _).mpr ⟨e,h⟩)
    let j : Owners A.basis f := ⟨a,⟨i,rfl⟩,out⟩
    exact ⟨j,o.mark j⟩
  · intro j h
    obtain ⟨e,he⟩ := (ordinary_all _ _ _).mp h
    exact j.property.2 e (he.trans (o.mark j))

theorem forget (p : Projection (allRows A.basis f) (mask column)) :
    Projection (A.rows f) (mask column) := by
  intro w hw hz
  have off (a) (ha : ¬(allRows A.basis f).Ordinary a) : ¬ (A.rows f).Ordinary a :=
    fun h => ha ((ordinary_all _ _ a).mpr (ordinary_in A f a h))
  exact p w (fun a ha => hw a (off a ha))
    (fun a ha hm => hz a (off a ha) (fun i hi => hm i ((sum_eq A f i).trans hi)))

theorem projection (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (first : o.system.FirstTarget) :
    Projection (A.rows f) (mask column) := by
  apply A.forget
  rw [← extra_column]
  exact o.system.projection_of_first (A.system_cographic o span cut)
    (A.system_distinct o del cut) o.coordinates (A.enumerates o span cut) first

end Physical
end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.Physical.projection
