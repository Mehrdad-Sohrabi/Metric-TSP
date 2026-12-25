import CloudCoverCanonicalForms
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compute distinct owners by comparing displayed binary forms.
The first identifier in each class has exactly the required owner. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair

def paired (s : Sheet) (r : LinkedRow) :=
  xorBits (width s) (form s (plant s.1 r)) (form s (mate s.1 r))

def accept (s : Sheet) (r : LinkedRow) :=
  !((full s).any fun w => form s w == paired s r) &&
    !((leftRows s.2).any fun t => decide (t.1.1 < r.1.1) && (paired s t == paired s r))

def owners (s : Sheet) := (leftRows s.2).filter (accept s)

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

namespace Record
variable (P : Record G u)

def leader (j : P.OwnersOf) : Fin m := owner P.A.basis P.f j

def left (j : P.OwnersOf) := P.lowRow (P.leader j)

theorem low_inj : Function.Injective P.lowRow :=
  fun _ _ h => P.key_injective (congrArg (fun t => t.1.1) h)

theorem paired_eq (i : Fin m) :
    paired (n,u) (P.lowRow i) = P.view (groupSum P.A.basis P.f i) := by
  simp only [paired,P.width_eq,P.plant_eq,P.mate_eq]
  have h := P.form_eq (.inl (some i))
  have k := P.form_eq (.inr (.inl i))
  change form (n,u) (P.branch _) = _ at h
  change form (n,u) (P.cord _) = _ at k
  rw [h,k]
  exact P.xor_view _ _

theorem ordinary_mem (w : Wire) : w ∈ full (n,u) ↔ ∃ i, P.wire i = w := by
  simp only [P.wire_listing.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]

theorem accept_iff (i : Fin m) :
    accept (n,u) (P.lowRow i) = true ↔ ∃ j, P.leader j = i := by
  simp only [accept,Bool.and_eq_true,Bool.not_eq_true',show ∀ b : Bool, (b = false) ↔ ¬ b = true from by decide,List.any_eq_true,
    P.ordinary_mem,P.low_mem,beq_iff_eq,decide_eq_true_iff]
  constructor
  · rintro ⟨h,hmin⟩
    have elig : Eligible P.A.basis P.f (groupSum P.A.basis P.f i) := by
      refine ⟨⟨i,rfl⟩,?_⟩
      intro a he
      exact h ⟨_,⟨a,rfl⟩,by erw [P.form_eq,P.paired_eq,← he]; rfl⟩
    let j : P.OwnersOf := ⟨_,elig⟩
    have hj : groupSum P.A.basis P.f (P.leader j) = groupSum P.A.basis P.f i := owner_value _ _ j
    refine ⟨j,P.key_injective (le_antisymm (Nat.add_le_add_right (P.canonical j i rfl) 1) ?_)⟩
    exact le_of_not_gt fun lt =>
      hmin ⟨_,⟨P.leader j,rfl⟩,lt,by rw [P.paired_eq,P.paired_eq,hj]⟩
  rintro ⟨j,rfl⟩
  have hj : groupSum P.A.basis P.f (P.leader j) = j.val := owner_value _ _ j
  constructor
  · rintro ⟨_,⟨a,rfl⟩,he⟩
    rw [P.form_eq,P.paired_eq,hj] at he
    exact j.property.2 a (P.view_inj he)
  rintro ⟨_,⟨k,rfl⟩,lt,he⟩
  rw [P.paired_eq,P.paired_eq,hj] at he
  exact Nat.not_lt_of_le (Nat.add_le_add_right (P.canonical j k (P.view_inj he)) 1) lt

theorem owner_listing : Lists (owners (n,u)) P.left := by
  have h : Lists (leftRows u) P.lowRow := P.lefts
  have nd := h.nodup_iff.mpr ((nodup_toList _).map P.low_inj)
  apply lists_of_nodup (nd.filter _) (fun _ _ e => owner_injective _ _ (P.low_inj e))
  intro r
  simp only [owners,List.mem_filter,P.low_mem]
  constructor
  · rintro ⟨⟨i,rfl⟩,ha⟩
    obtain ⟨j,rfl⟩ := (P.accept_iff _).mp ha
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨⟨_,rfl⟩,(P.accept_iff _).mpr ⟨j,rfl⟩⟩

def posOwner : P.OwnersOf ≃ Fin (owners (n,u)).length := (P.owner_listing.number default).choose

theorem posOwner_eq (j : P.OwnersOf) :
    (owners (n,u)).getD (P.posOwner j).val default = P.left j :=
  (P.owner_listing.number default).choose_spec j

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.posOwner_eq
