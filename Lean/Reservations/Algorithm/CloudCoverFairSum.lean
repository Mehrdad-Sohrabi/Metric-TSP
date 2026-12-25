import CloudCoverFairMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Weighting a finite sum of local functions uses only the largest
support size. In particular the sample need never be enumerated one
outcome per full mask. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 8100

theorem average_sum {I : Type} (W : Rows) (U : Finset I) (f : I → Bits → ℝ) :
    average W (fun x => ∑ i ∈ U, f i x) = ∑ i ∈ U, average W (f i) := by
  induction U using Finset.induction with
  | empty => simp [average]
  | @insert a S ha ih => simp only [sum_insert ha,average_add,ih]

theorem average_le_some (W : Rows) (h : 0 < W.length) (f : Bits → ℝ) :
    ∃ x ∈ W, average W f ≤ f x := by
  obtain ⟨x,hx,hf⟩ := W.toFinset.exists_max_image f (by
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil W (List.ne_nil_of_length_pos h)
    exact ⟨w,List.mem_toFinset.mpr hw⟩)
  have aux (L : Rows) (hs : L ⊆ W) : (L.map f).sum ≤ (L.length:ℝ)*f x := by
    induction L with
    | nil => simp
    | cons a L hl =>
      have ha := hf a (List.mem_toFinset.mpr (hs List.mem_cons_self))
      have hL := hl (fun b hb => hs (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      exact (add_le_add ha hL).trans_eq (add_comm _ _)
  refine ⟨x,List.mem_toFinset.mp hx,(div_le_iff₀ (by exact_mod_cast h : 0 < (W.length:ℝ))).mpr ?_⟩
  exact (aux W (fun _ hi => hi)).trans_eq (mul_comm _ _)

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.average_le_some
