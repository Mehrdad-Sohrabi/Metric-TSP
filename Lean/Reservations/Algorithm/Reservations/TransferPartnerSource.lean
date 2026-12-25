import Reservations.TransferMutualPanel
import Reservations.PaperUpperMarked

/-!
# What an active negative donor can supply

The requested increase is a lower bound on the negative source
even in a type-one row. The only subtracted key is 33, where the
source definition already guarantees the full unit.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z} {i j k M : J} {b : Bool}
    {x : Mask A} {s : J → Bool}

theorem request_src (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (lt : D.ht k < D.ht j) (act : x (D.mark k) = 0) (neg : s k ≠ b) :
    w.request k x s ≤ w.src j k b x s := by
  unfold OwnerPlan.request
  split
  next z => exact zero_le_src reg hh hw b lt z act neg
  split
  swap
  · exact (w.src_range _ _ _ _ _).1
  next h =>
    have n0 : number (Z k).code ≠ 0 := by omega
    obtain ⟨p,hp,hpc⟩ := single_of_code (Z:=Z) h
    let C := decide (x (D.value k b) = 0)
    rw [active_bit true b act]
    change w.need k C x s ≤ _
    have local' := w.needRange k p hp hpc C
    rw [← hp] at local'
    have bound := w.budget k p hp hpc b C
    have hi : (w.numbers k).refill C ≤ D.stageMean k b C false (Z k).eligible := by
      rw [(Z k).eligible_mean reg hh h]
      exact ((w.numbers k).refill_bounds C).2
    have floor := (D.extend_bounds (fun x s => (local' x s).2) bound hi x s).1
    have cap := (local' x s).2.trans (ind_le_one _)
    rw [OwnerPlan.src,freeMin,hw.stable_slot k b (History.coin lt x s),min_self]
    rw [slotSourceF,ite_eq_right neg]
    split
    · exact cap
    next no =>
      have n33 : ((Z k).item x s).key ≠ 33 := fun e => no ⟨act,h,e⟩
      apply le_min cap
      rw [le_div_iff₀ (by norm_num)]
      apply le_max_of_le_right
      rw [slotFloorF,ite_eq_left act,OwnerPlan.floor,ite_eq_right n0,ite_eq_left h]
      have empty : (Z k).event 33 x s = 0 := ind_zeroP n33
      rw [empty,sub_zero]
      unfold C at *
      linarith only [base_le Z k b x s,floor]

theorem table_src (hw : NeedsReadable w) (lt : D.ht k < D.ht j)
    (act : x (D.mark k) = 0) (neg : s k ≠ b) :
    tableSource (Z k).code ((Z k).read x s) ≤ w.src j k b x s := by
  rw [OwnerPlan.src,freeMin,hw.stable_slot k b (History.coin lt x s),min_self]
  exact slotSourceF_ge_table_all Z w.floor act neg (w.floor_nonneg k b x s)

theorem probe_full61 (t : Bool) (v : F) : 1 ≤ tableSource .l100 ⟨v,0,t,61⟩ := by
  rcases binary v with rfl|rfl
  · rw [table_C_probe,le_div_iff₀ (by norm_num),one_mul]
    have test : 50000000000 ≤ probe .l100 t 61 := by cases t <;> decide +kernel
    exact_mod_cast test
  rw [table_B_probeB,le_div_iff₀ (by norm_num),one_mul]
  have test : 50000000000 ≤ probeB .l100 t 61 := by cases t <;> decide +kernel
  exact_mod_cast test

/-- An active pair, with one endpoint at an equal or greater mark
top, cannot have layout 200 at that endpoint. -/
def TopExclusion (D : System I J A) := ∀ j (p : D.SinglePair j) k i b,
  D.mark j = D.mark k + D.value i b → level D k ≤ level D j → ¬ D.pairedChild j

end Reservations.Selection.System.Transfer

namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity Selection.System Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1250000
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

theorem top_exclusion (law : o.ChildLaw) (reg : o.system.Regular)
    (hh : o.system.Distinct) : TopExclusion o.system := by
  intro j p k i b e le hp
  have h := o.system.height_top reg (hh.nz k)
  have a : Transfer.level o.system j = o.system.ht p.k :=
    o.system.unique_top (o.system.height_top reg (hh.nz j))
      (o.system.repr_top _ _ p.earlier (p.pair.trans (add_comm _ _)))
  rcases (le.trans_eq a).eq_or_lt with tie|lo
  · exact o.no_level_paired law hh p hp e (tie ▸ h)
  exact o.no_strict_paired law hh p hp e h lo
end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Selection.System.Transfer.request_src
#print axioms Reservations.Cover.CycleTree.Order.top_exclusion
