import Reservations.SpokeAdvanceMergedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The second member's capacity has the unspent outside-mass
difference in addition to the usual principal-contact margin. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
open Bands
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}
variable {pay : Fin L.m → ℝ} {F G : Labels (n+1)}


theorem precise (L : d.Schedules hx) (i : Fin L.m) :
    (∑ e ∈ betweenEdges (L.V i) (L.C i), x e) + mateDifference x (L.step i) =
      L.cap i (L.V i) := by
  have mass := L.principal_massW i
  rw [outsideW_eq] at mass
  unfold Bands.Schedules.cap Incidence.Trial.z
  rw [(L.trial_eq i).1]
  change (∑ e ∈ betweenEdges (L.step i).V (L.C i), x e) + _ =
    1 + _ + (cutSum x (L.step i).V - 2)
  linarith only [mass]

theorem right_slack (hp : L.Principal i) (hg : G ⊆ betweenEdges (L.V i) (L.C i))
    (cost : ∀ e ∈ G, t ≤ c e) :
    L.sent t i (L.V i) + (∑ e ∈ G, x e) + mateDifference x (L.step i) ≤
      L.cap i (L.V i) := by
  have subset : L.bills t i (L.V i) ⊆ betweenEdges (L.V i) (L.C i) :=
    principal_bills hp (mem_insert_of_mem (mem_singleton_self _))
  have dis : Disjoint (L.bills t i (L.V i)) G := disjoint_left.mpr fun e he hf =>
    (L.bill_cost he).not_ge (cost e hf)
  rw [sent,← sum_union dis,← precise]
  exact add_le_add (mass_sub hx (union_subset subset hg)) le_rfl

theorem mate_low (hi : farClass L i) : mateDifference x (L.step i) ≤ 0.145 :=
  le_trans (le_add_of_nonneg_left (L.memberDeficit_nonneg hx i))
    ((deficit_control L i (direct_off L hi.1.2.1).1).1.trans hi.1.2.2.1.le)

theorem costly_pair (W : Realized L T) (hT : Greedy L.priorityKey T)
    (hi : farClass L i) (h : t ≤ c (W.plan.a i))
    (hf : F ⊆ betweenEdges (L.U i) (L.C i)) (hg : G ⊆ betweenEdges (L.V i) (L.C i))
    (cf : ∀ e ∈ F, t ≤ c e) (cg : ∀ e ∈ G, t ≤ c e) :
    mateDifference x (L.step i) + min 0.65 ((∑ e ∈ F, x e)+(∑ e ∈ G, x e)) ≤ W.ψ t i := by
  have hp := (direct_off L hi.1.2.1).1
  have lu : L.U i ∈ (L.step i).ends := mem_insert_self _ _
  have lv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have ht := W.total_low i t
  rw [W.corrected_eq,ite_eq_right h.not_gt]
  rw [ite_eq_right h.not_gt] at ht
  by_cases a : c (W.plan.alt i) < t ∨ c (W.plan.b i) < t
  · have lo := min_le_right (0.65:ℝ) ((∑ e ∈ F, x e)+(∑ e ∈ G, x e))
    linarith only [lo,ht,W.corrected_ge hT h a,principal_crossing hp lu hf cf,
      right_slack hp hg cg]
  have au := not_or.mp a
  have z₁ : L.sent t i (L.U i) = 0 := L.sent_none fun f hf =>
    au.1 (((W.repair i).2.2 f (principal_bills hp lu hf)).trans_lt (L.bill_cost hf))
  have z₂ : L.sent t i (L.V i) = 0 := L.sent_none fun f hf =>
    au.2 (((W.second i).2.2 f (principal_bills hp lv hf)).trans_lt (L.bill_cost hf))
  have lo := min_le_left (0.65:ℝ) ((∑ e ∈ F, x e)+(∑ e ∈ G, x e))
  linarith only [lo,ht,z₁,z₂,W.corrected_nn t i,L.cap_min lu,L.cap_min lv,mate_low hi]

theorem all_layers (W : Realized L T) (hT : Greedy L.priorityKey T)
    (hi : farClass L i) (t : ℝ) : mateDifference x (L.step i) ≤ W.ψ t i := by
  rcases le_or_gt t (c (W.plan.a i)) with h|h
  · simpa only [sum_empty,zero_add,min_eq_right (show (0:ℝ) ≤ 0.65 by norm_num),add_zero] using
      costly_pair W hT hi h (empty_subset _) (empty_subset _) (by simp) (by simp)
  have hp := (direct_off L hi.1.2.1).1
  have lu : L.U i ∈ (L.step i).ends := mem_insert_self _ _
  have lv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have ht := W.total_low i t
  rw [W.corrected_eq,ite_eq_left h]
  rw [ite_eq_left h] at ht
  have lhs : L.sent t i (L.U i) ≤ L.cap i (L.U i) := by
    simpa using principal_crossing (t:=t) hp lu (empty_subset _) (by simp)
  have count := W.counted hT t i
  rw [ite_eq_left h] at count
  have id : (L.trial i).z = 1-(L.trial i).x-(L.trial i).b := rfl
  by_cases hb : c (W.plan.b i) < t
  · rw [ite_eq_left hb] at count
    have cnt : 2 ≤ (L.bought T t i).card := by omega
    have c₂ : 2 ≤ W.corrected t i :=
      (show (2:ℝ) ≤ (L.bought T t i).card by exact_mod_cast cnt).trans
        (le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl))
    have rhs : L.sent t i (L.V i) + mateDifference x (L.step i) ≤ L.cap i (L.V i) := by
      simpa using right_slack (t:=t) hp (empty_subset _) (by simp)
    linarith only [lhs,rhs,c₂,id,ht,(L.valid i).2.1]
  rw [ite_eq_right hb] at count
  have cnt : 1 ≤ (L.bought T t i).card := by omega
  have c₁ : 1 ≤ W.corrected t i :=
    (show (1:ℝ) ≤ (L.bought T t i).card by exact_mod_cast cnt).trans
      (le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl))
  have z₂ : L.sent t i (L.V i) = 0 := L.sent_none fun f hf =>
    hb (((W.second i).2.2 f (principal_bills hp lv hf)).trans_lt (L.bill_cost hf))
  have high : 1 + (L.trial i).z ≤ L.cap i (L.V i) :=
    le_add_of_nonneg_right ((L.site i).child_excess hx ((L.avail i).sub (L.avail i).right))
  linarith only [lhs,high,c₁,id,ht,z₂,mate_low hi,(L.valid i).2.1,(L.valid i).2.2.2,
    show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]]

end Reservations.Assembly.Discount.Cutoff.Mate
#print axioms Reservations.Assembly.Discount.Cutoff.Mate.all_layers
