import CloudExteriorPrefix
import CloudExteriorLaw

namespace Reservations.Exterior.Code
open Finset TSPGap Trees
open MetricTSP (edgeVec edgeEntry edgePairs)
set_option maxHeartbeats 860000
variable {n : ℕ} {R : Type} [AddCommMonoid R]

def roots (n : ℕ) := (List.range n).map (fun j => (j,n))

theorem sum_roots (n : ℕ) (f : Pair → R) :
    ((roots n).map f).sum = ∑ a : RootLabel n, f (code a.val) := by
  have nd : (roots n).Nodup := List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
  have eq : (roots n).toFinset = (cutEdges {Fin.last n}).image code := by
    ext e
    rw [List.mem_toFinset,roots,List.mem_map,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      let j : Fin n := ⟨i,List.mem_range.mp hi⟩
      have neq : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last _
      refine ⟨s(j.castSucc,Fin.last n),?_,?_⟩
      · simp [mem_cutEdges_pair,neq]
      rw [code_mk,min_eq_left (show j.castSucc.val ≤ (Fin.last n).val from j.isLt.le),
        max_eq_right (show j.castSucc.val ≤ (Fin.last n).val from j.isLt.le)]
      rfl
    rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := root_end (n:=n) ⟨a,ha⟩
    change a = s(Fin.last n,i.castSucc) at hi
    refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    rw [hi,code_mk,min_eq_right (show i.castSucc.val ≤ (Fin.last n).val from i.isLt.le),
        max_eq_left (show i.castSucc.val ≤ (Fin.last n).val from i.isLt.le)]
    rfl
  rw [← List.sum_toFinset _ nd,eq,sum_image (code_injective _).injOn]
  exact (Finset.sum_coe_sort _ _).symm

theorem sum_edges (n : ℕ) (f : Pair → R) :
    ((edgePairs n).map f).sum = ∑ e ∈ edgeFinset n, f (code e) := by
  have eq : (edgePairs n).toFinset = (edgeFinset n).image code := by
    ext e
    rw [List.mem_toFinset,←code_order,List.mem_map,mem_image]
    simp only [in_order]
  rw [← List.sum_toFinset _ (MetricTSP.nodup_edgePairs n),eq,sum_image (code_injective _).injOn]

def entry (n : ℕ) (costs : List ℚ) (e : Pair) := edgeEntry (n+1) costs e.1 e.2

theorem entry_real (costs : List ℚ) (e : Edge (n+1)) :
    (entry n costs (code e):ℝ) = edgeVec (n+1) costs e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [entry,code_mk,MetricTSP.edgeVec_mk]
    rcases le_total u.val v.val with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp only [min_eq_right h,max_eq_left h]
      rw [MetricTSP.edgeEntry_comm]

theorem has_iff (T : Sample n) (e : Edge n) :
    stat (fun g => (decide (g = code e)).toNat) T = 1 ↔ e ∈ T.val := by
  rw [stat_eq_bit]
  have eq : code e ∈ T.val.image code ↔ e ∈ T.val :=
    by simp [(code_injective n).eq_iff]
  by_cases he : e ∈ T.val <;> simp [eq,he]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.sum_roots
