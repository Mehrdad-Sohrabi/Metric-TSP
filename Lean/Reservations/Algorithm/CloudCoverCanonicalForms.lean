import CloudCoverCanonicalHooks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Correctness and separation of the binary forms. Every chord is
tested, so comparison of the printed forms detects equality of rows. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open Fair
namespace Record
variable (P : Record G u)

theorem cell_iff (i) (j : Fin m ⊕ Aux K) :
    cell (n,u) (P.wire i) (P.cord j) = true ↔ P.D.raw i j = 1 := by
  cases i with
  | inl i =>
    have h : (trees (n,u)).contains (P.branch i) = true :=
      List.contains_iff_mem.mpr (P.tree_listing.mem_iff.mpr (List.mem_map.mpr ⟨i,by simp,rfl⟩))
    erw [cell,ite_eq_left h]
    exact P.crosses_iff i j
  | inr k =>
    have h : ¬ (trees (n,u)).contains (P.cord k) = true := by
      intro e
      obtain ⟨i,_,he⟩ := List.mem_map.mp (P.tree_listing.mem_iff.mp (List.contains_iff_mem.mp e))
      have eq := P.injective (a₁ := .inl i) (a₂ := .inr k) (congrArg Prod.fst he)
      cases eq
    erw [cell,ite_eq_right h]
    have hj : (P.cord j).1 = (P.cord k).1 ↔ j = k :=
      ⟨fun ht => Sum.inr.inj (P.injective (a₁ := .inr j) (a₂ := .inr k) ht),
        by rintro rfl; rfl⟩
    rw [beq_iff_eq]
    change (P.cord j).1 = (P.cord k).1 ↔ @ite F (j=k) (Classical.propDecidable _) 1 0 = 1
    by_cases eq : j = k <;> simp [hj,eq]

theorem bit_iff (i) (k : ℕ) : bitAt (n,u) (P.wire i) k = true ↔
    P.D.test k (P.D.raw i) = 1 := by
  simp only [bitAt,List.any_eq_true,P.hook_listing.mem_iff,List.mem_map,mem_toList,
    mem_univ,true_and,Bool.and_eq_true,beq_iff_eq]
  change _ ↔ testAt P.index k (P.D.raw i) = 1
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl,h⟩
    rw [at_index P.ordered.inj]
    exact (P.cell_iff i j).mp h
  intro h
  by_cases a : ∃ j, P.index j = k
  · obtain ⟨j,rfl⟩ := a
    rw [at_index P.ordered.inj] at h
    exact ⟨_,⟨j,rfl⟩,rfl,(P.cell_iff i j).mpr h⟩
  rw [testAt,dite_eq_right a] at h
  exact (zero_ne_one h).elim

theorem form_eq (i) : form (n,u) (P.wire i) = query P.D i := by
  rw [form,P.width_eq]
  apply List.filter_congr
  intro k _
  exact Bool.eq_iff_iff.mpr ((P.bit_iff _ _).trans decide_eq_true_iff.symm)

def view (a : P.A.Chord → F) := queryAt P.D P.D.n a

theorem seen (a : P.A.Chord → F) (k : ℕ) :
    k ∈ P.view a ↔ P.D.test k a = 1 := by
  simp only [view,queryAt,List.mem_filter,List.mem_range,decide_eq_true_iff]
  exact and_iff_right_of_imp fun h => lt_of_not_ge (fun hk => zero_ne_one ((P.below a k hk).symm.trans h))

theorem view_inj : Function.Injective P.view := by
  intro a b he
  funext j
  have h : P.D.test (P.index j) a = 1 ↔ P.D.test (P.index j) b = 1 := by
    rw [← P.seen,← P.seen,he]
  change testAt P.index (P.index j) a = 1 ↔ testAt P.index (P.index j) b = 1 at h
  rw [at_index P.ordered.inj,at_index P.ordered.inj] at h
  rcases Parity.binary (a j) with ha|ha <;> rcases Parity.binary (b j) with hb|hb <;>
    simp [ha,hb] at h ⊢

theorem xor_view (a b : P.A.Chord → F) :
    xorBits P.D.n (P.view a) (P.view b) = P.view (a+b) := by
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  have mem (x : P.A.Chord → F) :
      (P.view x).contains k = decide (P.D.test k x = 1) :=
    Bool.eq_iff_iff.mpr ((List.contains_iff_mem.trans (P.seen x k)).trans decide_eq_true_iff.symm)
  rw [mem,mem,map_add]
  rcases Parity.binary (P.D.test k a) with ha|ha <;>
    rcases Parity.binary (P.D.test k b) with hb|hb <;> simp [ha,hb,Parity.double_zero]

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.form_eq
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.view_inj
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.xor_view
