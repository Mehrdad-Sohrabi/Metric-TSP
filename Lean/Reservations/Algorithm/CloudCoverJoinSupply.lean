import CloudCoverJoinMatrix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Both arms of each positive occurrence supply the terminal
multiset for the simple-graph join computation. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
variable {V E : Type} [Fintype E] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : E → ℚ}

def favorable (d : E → ℚ) := univ.filter fun e => 0 < d e

theorem count_items (h : Lists A (B.item d)) : A.length = k := by
  rw [h.length_eq,List.length_map,length_toList,card_univ,Fintype.card_congr B.pos,
    Fintype.card_fin]

theorem leg_copies (h : Lists A (B.item d)) (b : Bool) :
    Cable.Copies ((favorable d).val.map (B.arm b)) ((A.filter positive).map (leg n b)) := by
  have tr : Relation.Comp (· = List.map (B.item d) ·) List.Perm A (univ : Finset E).toList := by
    rw [List.eq_map_comp_perm]
    exact h
  obtain ⟨L,rfl,perm⟩ := tr
  let z := L.filter (positive ∘ B.item d)
  have eq : favorable d = z.toFinset := by
    ext e
    rw [List.mem_toFinset]
    simp [z,favorable,perm.mem_iff,positive,item]
    exact ⟨fun he => decide_eq_true he,fun he => of_decide_eq_true he⟩
  have nd : z.Nodup := (perm.nodup_iff.mpr (Finset.nodup_toList univ)).filter _
  have val : (favorable d).val = (z : Multiset E) := by
    rw [eq,List.toFinset_val,List.dedup_eq_self.mpr nd]
  rw [val,List.filter_map,List.map_map]
  exact mapped_copies _ _ _ (B.leg_names d b)

theorem lift_val (S : Finset E) :
    (B.lift S).val = S.val.map (B.arm false) + S.val.map (B.arm true) := by
  rw [lift,halves,← disjUnion_eq_union _ _ (B.disjoint S S)]
  change (S.image (B.arm false)).val + (S.image (B.arm true)).val = _
  have eq (b : Bool) : (S.image (B.arm b)).val = S.val.map (B.arm b) := by
    let f := (⟨B.arm b,B.arm_inj b⟩ : E ↪ Sym2 (Fin (n+k)))
    exact (congrArg Finset.val (Finset.map_eq_image f S)).symm
  rw [eq,eq]

theorem request_repr (h : Lists A (B.item d)) :
    Represents (request (n,A)).2 (B.lift (favorable d)).val := by
  rw [lift_val]
  exact ((leg_copies h false).append (leg_copies h true)).multiset

theorem solve_spec {solve : JoinSolver} (hs : Solves solve) (h : Lists A (B.item d)) :
    ∃ J : Finset (Sym2 (Fin (n+k))),
      Best (realCost (weights (n+k) (n,A))) (B.lift (favorable d)) J ∧
      Represents (solve (request (n,A))) J.val := by
  have p : (request (n,A)).1 = input (weights (n+k) (n,A)) := by
    rw [request_price]
    exact congrArg (fun m => input (weights (n+m) (n,A))) (count_items h)
  obtain ⟨J,best,out⟩ := hs (weights (n+k) (n,A)) (B.lift (favorable d)) _
    (weight_nn h) (B.loopless (favorable d) (favorable d)) (request_repr h)
  rw [← p] at out
  exact ⟨J,best,out⟩

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.solve_spec
