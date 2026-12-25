import Reservations.TransferMatrix

/-!
# Uniform endpoint states for the residual charges

The residual event has the same count at either endpoint. Under a
fixed stage of one endpoint, fixing the other endpoint's state costs
exactly a factor two. The shift fixes the first owner's canonical
slot even when the second endpoint comes earlier in the order.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool}
    {x : Mask A} {s : J → Bool}

/-- Conditional probability of a live edge, with no split yet. -/
def mass (Z : D.Family) (j k i : J) (b : Bool) :=
  2 * D.mean (fun x s => ind (live Z j k i b x s))

theorem mass_symm (Z : D.Family) (j k i : J) (b : Bool) :
    mass Z j k i b = mass Z k j i b := by
  unfold mass
  congr 2
  funext x s
  apply ind_iff
  exact ⟨live.swap,live.swap⟩

theorem mass_nn (Z : D.Family) (j k i : J) (b : Bool) :
    0 ≤ mass Z j k i b :=
  mul_nonneg (by norm_num)
    ((D.mean_const 0).symm.le.trans (D.mean_mono (fun _ _ => ind_nonneg _)))

theorem own_stage {d C : Bool} (h : D.stage j d C false x s ≠ 0) : own D j x = C := by
  have ok : x (D.mark j) = 0 ∧ decide (x (D.value j d) = 0) = C ∧ decide (s j = d) = false := by
    by_contra no
    exact h (ind_zeroP no)
  rw [own,active_bit false d ok.1,ok.2.1]

theorem peer_stage (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (j k i : J) (b d C B : Bool) :
    D.stageMean j d C false
      (fun x s => ind (own D k x = B) * ind (live Z j k i b x s)) = mass Z j k i b / 2 := by
  by_cases any : ∃ x s, live Z j k i b x s
  swap
  · push Not at any
    simp [stageMean,mass,ind,any,D.mean_const]
  obtain ⟨x,s,hit⟩ := any
  have tie := hit.1
  have top := top_le reg hh j
  have lo := tie.symm.trans_lt (top_le reg hh k)
  have ne : D.ht j ≠ D.ht k := by
    intro e
    have rel := hit.2.1.2.2.1
    rw [D.inj e] at rel
    exact D.slot_ne i b (by rw [← cancel_left rel,double_zero])
  obtain ⟨δ,z⟩ := shift_exists D (D.ht k) (D.bound k)
  have zero : δ (D.mark j) = 0 := z.low
    (fun n hn => (D.height_top reg (hh.nz j)).1 n (lo.trans_le hn))
  have v : δ (D.value j false) = 0 := by
    rcases lt_or_gt_of_ne ne with l|h
    · exact z.low (fun n hn => (D.top j false).1 _ (l.trans_le hn))
    exact z.fix _ h
  have bit : δ (D.value j d) = 0 := by rw [active_bit d false zero,v]
  let g : Draw J A := fun x s => ind (live Z j k i b x s)
  let h : Draw J A := fun x s => D.stage j d C false x s * g x s
  have same : ∀ x s, h (x+δ) s = h x s := by
    intro x s
    unfold h g
    rw [z.same (live_at reg hh Z k i b lo)]
    simp only [stage,LinearMap.add_apply,bit,zero,add_zero]
  have charge : D.stageMean j d C false g = mass Z j k i b := by
    rw [stage_charge (early_of_readable ((live_at reg hh Z k i b top).comp ind)),
      chargeMean,mass]
    suffices eq : (fun x s => miss (D.mark j) x * g x s) = g by rw [eq]
    funext x s
    by_cases a : live Z j k i b x s
    · simp [miss,g,ind,a.2.1.1]
    simp [g,ind,a]
  change 8 * D.mean h = _ at charge
  have eq : (fun x s => D.stage j d C false x s * (ind (own D k x = B) * g x s)) =
      fun x s => ind (decide (x (D.value k false) = 0) = B) * h x s :=
    funext fun x => funext fun s => mul_left_comm _ _ _
  rw [stageMean,eq,z.half (D.top k false) B same]
  linarith only [charge]

namespace StateTable
variable (T : StateTable Z)

def payment (j : J) (r : J × J × Bool) : Draw J A := fun x s =>
  ind (live Z j r.1 r.2.1 r.2.2 x s) * T.fee j r.1 r.2.1 r.2.2 (own D j x) (own D r.1 x)

theorem payment_nn (j : J) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ T.payment j r x s :=
  mul_nonneg (ind_nonneg _) (T.fee_nonneg _ _ _ _ _ _)

theorem payment_mean (reg : D.Regular) (hh : D.Distinct) (j : J)
    (r : J × J × Bool) (d C : Bool) :
    D.stageMean j d C false (T.payment j r) =
      ∑ B : Bool, mass Z j r.1 r.2.1 r.2.2 / 2 * T.fee j r.1 r.2.1 r.2.2 C B := by
  obtain ⟨k,i,b⟩ := r
  let part (B : Bool) : Draw J A := fun x s =>
    T.fee j k i b C B * (ind (own D k x = B) * ind (live Z j k i b x s))
  have eq : D.stageMean j d C false (T.payment j (k,i,b)) =
      D.stageMean j d C false (fun x s => ∑ B, part B x s) := by
    unfold stageMean
    congr 2
    funext x s
    by_cases a : D.stage j d C false x s = 0
    · rw [a,zero_mul,zero_mul]
    dsimp only
    rw [sum_eq_single_of_mem (own D k x) (mem_univ _)]
    · simp [payment,part,own_stage a,ind,mul_comm]
    intro B _ ne
    simp [part,ind,Ne.symm ne]
  rw [eq,stage_sum univ part]
  apply sum_congr rfl
  intro B _
  unfold part
  rw [D.stage_mul,peer_stage reg hh,mul_comm]
end StateTable
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.StateTable.payment_mean
