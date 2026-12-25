import CloudJointParity
import Reservations.Pricing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Arbitrary finite families of simultaneous reservations

The order of the records gives the indices of the tests. It is possible
for several records to have the same replacement and allowed set.
One record is required per reservation occurrence. -/
namespace Reservations.Paper.Cable
open TSPGap RecursiveTSP.Pricing Finset RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 720000
set_option maxRecDepth 8200

abbrev Source := Flex.Index × City × Rows

def Marks {n : ℕ} (A : Finset (Label n)) (L : Rows) : Prop :=
  ∀ u v : Fin n, (u.val,v.val) ∈ L ∨ (v.val,u.val) ∈ L ↔ s(u,v) ∈ A

def Instructions {n : ℕ} {ι : Type*} [DecidableEq ι] (D : Finset ι)
    (replacement : ι → Label n) (U : ι → Finset (Fin n)) (S : ι → Finset (Label n))
    (rows : List Source) : Prop :=
  ∃ (z : List ι) (p : ι → Source), z.Nodup ∧ z.toFinset = D ∧ rows = z.map p ∧
    ∀ i ∈ D, Names (replacement i) (p i).1 ∧ Side (U i) (p i).2.1 ∧ Marks (S i) (p i).2.2

noncomputable section
variable {ι : Type*} [DecidableEq ι] {n : ℕ} {D : Finset ι} {z : List ι} {p : ι → Source}
  {replacement : ι → Label n} {U : ι → Finset (Fin n)} {S : ι → Finset (Label n)}

theorem Records.marks {A : Finset (Label n)} {L : Rows} (h : Records A L) : Marks A L := by
  intro u v
  rw [h u v,h v u,Sym2.eq_swap (a:=v) (b:=u),or_self]

theorem Marks.image {A : Finset (Label n)} {L : Rows} (h : Marks A L) (e : Label n) :
    Sym2.map Fin.val e ∈ L.map (fun x => s(x.1,x.2)) ↔ e ∈ A := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(u.val,v.val) ∈ _ ↔ _
    rw [List.mem_map,← h u v]
    constructor
    · rintro ⟨⟨a,b⟩,he,eq⟩
      change s(a,b) = s(u.val,v.val) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl he
      exact Or.inr he
    rintro (h|h)
    · exact ⟨_,h,rfl⟩
    exact ⟨_,h,Sym2.eq_swap⟩

namespace Instructions
variable (nd : z.Nodup) (all : z.toFinset = D)

include all in
theorem at_mem (j : Fin z.length) : z.get j ∈ D := by
  rw [← all,List.mem_toFinset]
  exact List.get_mem _ _

include all in
theorem at_image : univ.image z.get = D := by
  ext i
  rw [← all,mem_image,List.mem_toFinset,List.mem_iff_get]
  simp

include all nd in
theorem at_copies (f : ι → Label n) :
    copies univ (fun j => f (z.get j)) = copies D f := by
  conv_rhs => rw [←at_image all]
  rw [copies,copies,image_val_of_injOn (List.nodup_iff_injective_get.mp nd).injOn,
    Multiset.map_map]
  rfl

include all nd in
theorem at_missed (f : ι → Label n) (S : ι → Finset (Label n)) (J : Finset (Label n)) :
    copies (Reservations.missed univ (fun j => S (z.get j)) J) (fun j => f (z.get j)) =
      copies (Reservations.missed D S J) f := by
  have eq : (Reservations.missed univ (fun j => S (z.get j)) J).image z.get =
      Reservations.missed D S J := by
    rw [Reservations.missed,Reservations.missed,←at_image all,filter_image]
  rw [←eq,copies,copies,image_val_of_injOn (List.nodup_iff_injective_get.mp nd).injOn,
    Multiset.map_map]
  rfl

include all nd in
theorem at_sum (f : ι → ℝ) :
    (∑ j, f (z.get j)) = ∑ i ∈ D, f i := by
  rw [←at_image all,sum_image (List.nodup_iff_injective_get.mp nd).injOn]

end Instructions
end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.Instructions.at_missed
