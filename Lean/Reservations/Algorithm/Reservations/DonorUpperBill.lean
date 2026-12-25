import Reservations.DonorPivot

/-!
# §13, paying additional positive upper tests on an unrepresented row

Add every positive upper test for which the lower mark is nonzero.
The same three prices still hold. In particular, an incidence restored
by omitting such a test can be charged to the same endpoint.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (hz : Z j = .single q) (hpc : ¬D.pairedChild j)
    (un : ¬D.Represented (row q))

def envelope (Z : D.Family) (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  primary Z j x s ∨ (D.PositiveC x s q.k (!q.c) ∧ x (D.mark q.i) ≠ 0)

def cost (Z : D.Family) (q : D.SinglePair j) :=
  16384 * D.chargeMean j (fun x s => ind (envelope Z q x s))

include hz hpc in
theorem no55 (ev : envelope Z q x s) : ((Profile.single q).item x s).key ≠ 55 :=
  ev.elim (no_primary55 q hz hpc) (fun h key => h.2 (key_properties q key).2.1)

include reg hh hz hpc un in
theorem slot (ev : envelope Z q x s) : D.PositiveC x s q.k (!q.c) :=
  ev.elim (primary_slot reg hh q hz hpc un) And.left

include reg hh hz hpc un
theorem estimate (g : Draw J A)
    (ok : ∀ x s, g x s ≠ 0 → g x s ≤ 1 ∧ D.PositiveC x s q.k (!q.c) ∧
      ¬envelope Z q x s ∧ ((Profile.single q).item x s).key ≠ 55) :
    cost Z q + 16384 * D.chargeMean j g ≤ 1536 := by
  let m := fun x s => ind (envelope Z q x s)
  let f := (Profile.single q).event 55
  have h : D.chargeMean j (fun x s => m x s + f x s + g x s) ≤
      D.chargeMean j (D.singleCharge q.k (!q.c)) := by
    apply D.charge_mono
    intro x s
    by_cases hit : g x s = 0
    swap
    · obtain ⟨le,pc,off,key⟩ := ok x s hit
      simpa [m,f,ind,Profile.event,off,key,charge_unit pc] using le
    rw [hit,add_zero]
    by_cases ev : envelope Z q x s
    · rw [charge_unit (slot reg hh q hz hpc un ev)]
      simp [m,f,ind,Profile.event,ev,no55 q hz hpc ev]
    by_cases key : ((Profile.single q).item x s).key = 55
    · rw [charge_unit (key_properties q key).1]
      simp [m,f,ind,Profile.event,ev,key]
    simp only [m,f,ind,Profile.event,ev,key,ite_false,zero_add]
    exact mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
  rw [D.charge_add _ (fun x s => m x s + f x s) g,D.charge_add,D.single_mean hh reg q.below,
      key_cost reg hh q hpc] at h
  change 16384 * D.chargeMean j m + _ ≤ _
  linarith

theorem extended1408 (lt : D.ht q.i < D.height (D.mark q.k))
    (rep : D.Represented (D.mark q.k)) : cost Z q ≤ 1408 := by
  obtain ⟨M,k,c,b,lo,e⟩ := rep
  have ht := D.repr_top c b lo e
  have hm := D.unique_top ht (D.height_top reg (hh.nz q.k))
  have top : D.Top (D.ht M) (row q) :=
    top_add_below ht (value_below_of_lt (D:=D) q.b (lt.trans_eq hm.symm))
  have good (x : Mask A) (s : J → Bool) (hit : ind (extraHit q M x s) ≠ 0) :
      ind (extraHit q M x s) ≤ 1 ∧ D.PositiveC x s q.k (!q.c) ∧
        ¬envelope Z q x s ∧ ((Profile.single q).item x s).key ≠ 55 := by
    have ev : extraHit q M x s := by by_contra no; simp [ind,no] at hit
    refine ⟨ind_le_one _,extra_slot q ev,fun p => p.elim (extra_off reg hh q hz hpc un top ev) (fun h => h.2 ev.2.2.2.1),?_⟩
    exact fun he => (key_properties q he).2.2 ev.2.2.2.2.2.2.2
  have h := estimate reg hh q hz hpc un _ good
  linarith only [h,extra_mass reg q M]

theorem extended1024 (lt : D.height (D.mark q.k) < D.ht q.i) :
    cost Z q ≤ 1024 := by
  let g := fun x s => (Profile.single q).event 55 x (flip q.i s)
  have hg : D.chargeMean j g = 1/32 := by
    have e := D.mean_flip q.i (fun x s => miss (D.mark j) x * (Profile.single q).event 55 x s)
    exact (congrArg ((2:ℝ) * ·) e).trans (key_cost reg hh q hpc)
  have ok (x : Mask A) (s : J → Bool) (hit : g x s ≠ 0) :
      g x s ≤ 1 ∧ D.PositiveC x s q.k (!q.c) ∧
        ¬envelope Z q x s ∧ ((Profile.single q).item x s).key ≠ 55 := by
    have key : ((Profile.single q).item x (flip q.i s)).key = 55 := by
      by_contra no
      simp [g,Profile.event,ind,no] at hit
    obtain ⟨pc,act,neg⟩ := key_properties q key
    have ne : q.k ≠ q.i := fun h => q.earlier.ne (congrArg D.ht h.symm)
    refine ⟨ind_le_one _,?_,fun ev => ev.elim (fun p => primary_high reg hh q hz hpc un lt p act) (fun h => h.2 act),?_⟩
    · simpa [PositiveC,flip,ne] using pc
    intro h
    have no := (key_properties q h).2.2
    cases b : q.b <;> cases o : s q.i <;> simp [b,o,flip] at no neg
  have h := estimate reg hh q hz hpc un g ok
  linarith

theorem cap (r : ℕ) : cost Z q ≤ firstCount q r := by
  rw [firstCount,ite_eq_right un]
  split
  next lt => exact_mod_cast extended1024 reg hh q hz hpc un lt
  split
  next h => exact_mod_cast extended1408 reg hh q hz hpc un h.1 h.2
  have one := estimate reg hh q hz hpc un (fun _ _ => 0) (by simp)
  simpa [chargeMean,D.mean_const] using one

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.cap
