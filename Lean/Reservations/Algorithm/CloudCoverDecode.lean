import CloudCoverMain
import CloudEulerRepair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover a binary coordinate pair from its physical label.
All ordered pairs are searched, including diagonals. The price
proof uses the symmetric label, independent of the order returned. -/
namespace Reservations.Paper.DirectedLP
open Finset Paths.Graphic Flex Cover RecursiveTSP.Pricing Cable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8200

def coordinates (n h : ℕ) : Pair :=
  ((indices n).filter fun e => Cable.tie e + 1 == h).getD 0 (0,0)

noncomputable section
open scoped Classical
variable {n : ℕ} {I J : Type} [Fintype I]

theorem coordinates_names (e : Edge n) :
    Names e (coordinates n (Scan.number e+1)) := by
  have h : ∃ p, p ∈ (indices n).filter (fun v => Cable.tie v + 1 == Scan.number e+1) := by
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨(u.val,v.val),List.mem_filter.mpr
        ⟨(indices_iff ..).mpr ⟨u.isLt,v.isLt⟩,beq_iff_eq.mpr (congrArg Nat.succ (Cable.tie_eq u v))⟩⟩
  obtain ⟨p,hp⟩ := h
  obtain ⟨hmem,heq⟩ := List.mem_filter.mp (first_mem (0,0) hp)
  obtain ⟨u,v⟩ := (indices_iff ..).mp hmem
  let a : Fin n := ⟨_,u⟩
  let b : Fin n := ⟨_,v⟩
  exact ⟨a,b,Scan.number_inj ((Cable.tie_eq a b).symm.trans
    (Nat.add_right_cancel (beq_iff_eq.mp heq))).symm,rfl⟩

theorem mapped_copies (z : List I) (f : I → Edge n) (g : I → Pair)
    (good : ∀ i, Names (f i) (g i)) :
    Copies ((z : Multiset I).map f) (z.map g) := by
  induction z with
  | nil => exact .nil
  | cons i z ih => exact .add (good i) ih

theorem printed_copies {f : I → Edge n} {rows : List J} {g : I → J}
    (listed : Lists rows g) (label : J → ℕ) (select : J → Bool) (b : I → Bool)
    (test : ∀ i, select (g i) = b i)
    (price : ∀ i, label (g i) = Scan.number (f i)+1) :
    Copies (copies (Cover.chosen b) f) ((rows.filter select).map (fun j => coordinates n (label j))) := by
  have tr : Relation.Comp (· = List.map g ·) List.Perm rows (univ : Finset I).toList := by
    rw [List.eq_map_comp_perm]
    exact listed
  obtain ⟨L,rfl,perm⟩ := tr
  let z := L.filter (select ∘ g)
  have eq : Cover.chosen b = z.toFinset := by
    ext i
    simp [z,Cover.chosen,perm.mem_iff,test]
  have nd : z.Nodup := (perm.nodup_iff.mpr (Finset.nodup_toList univ)).filter _
  have val : (Cover.chosen b).val = (z : Multiset I) := by
    rw [eq,List.toFinset_val,List.dedup_eq_self.mpr nd]
  rw [copies,val,List.filter_map,List.map_map]
  exact mapped_copies _ _ _ (fun i => by simp only [Function.comp_apply,price]; exact coordinates_names _)

theorem selected_copies (b : I → Bool) (f : I → Edge n) :
    copies (Cover.chosen b) f = ∑ i, if b i then ({f i} : RecursiveTSP.Pricing.Edges n) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_eq_multiset_sum,copies]
  exact (show (((Cover.chosen b).val.map f).map (fun e => ({e} : RecursiveTSP.Pricing.Edges n))).sum =
    ((Cover.chosen b).val.map f) from Multiset.sum_map_singleton _).symm.trans
      (by rw [Multiset.map_map]; rfl)

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.coordinates_names
#print axioms Reservations.Paper.DirectedLP.printed_copies
