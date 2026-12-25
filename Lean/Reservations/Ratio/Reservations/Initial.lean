import Reservations.RegionList
import Reservations.TrialTails

/-!
# Initial failure factors and their LP means

The intensity parameters of a candidate sum to lambda times its
exterior mass. This is proved by assigning every exterior label to
its unique merge in the hierarchy.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {x : Vec n} {D : Finset (Shore n)} {P Q U : Shore n} {lam : ℝ}

theorem exit_above (nested : Nested D) (hp : P ∈ D) (hq : Q ∈ D) (sub : U ⊆ P)
    {f : Label n} (hin : f ∈ internalEdges Q) (he : f ∈ outer P U) :
    P ⊂ Q := by
  rw [outer_eq sub] at he
  obtain ⟨hc,hn⟩ := mem_sdiff.mp he
  by_cases eq : P = Q
  · subst Q; exact (hn hin).elim
  rcases nested P hp Q hq eq with hd|lt|lt
  · exact (side_no_cross (.inr (hd.symm.mono_right sub)) hin hc).elim
  · exact lt
  · exact (hn (internalEdges_mono lt.1 hin)).elim

theorem owner_sum (nested : Nested D) (top : univ ∈ D) (sub : U ⊆ P)
    (x : Vec n) :
    (∑ Q ∈ D, ∑ f ∈ mergeLabels D Q ∩ outer P U, x f) = pairSum x U Pᶜ := by
  rw [← outer_weight x sub]
  have aux (Q) : (∑ f ∈ mergeLabels D Q ∩ outer P U, x f) =
      ∑ f ∈ outer P U, if f ∈ mergeLabels D Q then x f else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  have hn : ¬f.IsDiag := by
    rw [outer_eq sub] at hf
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp (mem_sdiff.mp hf).1
    exact fun h => mem_compl.mp hv ((Sym2.mk_isDiag_iff.mp h) ▸ hu)
  obtain ⟨Q,hq,he⟩ := merge_exists top hn
  rw [sum_eq_single_of_mem Q hq,ite_eq_left he]
  intro S hs hne
  exact ite_eq_right (fun hh => disjoint_left.mp (merge_disjoint nested hs hq hne) hh he)

theorem intensity_total (nested : Nested D) (top : univ ∈ D) (hp : P ∈ D) (sub : U ⊆ P)
    (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (hu : lam ≤ 1)
    (valid : 0 ≤ Panel.weight x P U) :
    (∑ Q ∈ D, intensity x lam (mergeLabels D) P U Q) = lam * pairSum x U Pᶜ := by
  rw [← owner_sum nested top sub,mul_sum]
  refine sum_congr rfl fun Q hq => ?_
  by_cases lt : P ⊂ Q
  · exact intensity_eq hx hl hu _ sub valid lt
  have empty : mergeLabels D Q ∩ outer P U = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun f hf => ?_
    obtain ⟨hf,he⟩ := mem_inter.mp hf
    exact lt (exit_above nested hp hq sub (mem_filter.mp hf).1 he)
  simp [intensity,lt,empty]

theorem initial_tails (nested : Nested D) (top : univ ∈ D) (hp : P ∈ D) (sub : U ⊆ P)
    (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (hu : lam ≤ 0.62)
    (valid : 0 ≤ Panel.weight x P U) :
    let b := pairSum x U Pᶜ
    let r := intensity x lam (mergeLabels D) P U
    let first := Trial.tail D r 1
    let second := Trial.tail D r 2
    second ≤ lam*b - first ∧ lam*b - first ≤ (lam*b)^2/2 ∧
    second ≤ 1-(1+lam*b)*Real.exp (-(lam*b)) ∧
    second ≤ Trial.poly (lam*b) ∧
    (0.60 ≤ b → second ≤ 0.155*b^2) ∧
    (0.90 ≤ b → second ≤ 0.145*b^2) := by
  have hn : 0 ≤ pairSum x U Pᶜ := by
    rw [← outer_weight x sub]
    exact sum_nonneg fun f _ => hx.1 f
  exact Trial.estimates (intensity_prob x lam (mergeLabels D) P U) hu hn (sub_nonneg.mp valid)
    (intensity_total nested top hp sub hx hl (by linarith only [hu]) valid)

end Reservations.Exterior.Exchange
