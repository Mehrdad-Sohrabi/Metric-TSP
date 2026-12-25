import Reservations.PaperSourceSame
import Reservations.PaperSourceLower

/-!
# A lower single panel never consumes the whole upper bonus

On the lower donor's C event, its two witnesses have the same first
bit. Keep all mask bits fixed and sum the table over the two independent
orientation coins. The unused space in the four clipped entries totals
at least one even with the integer rounding of the table.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2400000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

def two_key (w y z : F) (a d : Bool) := 10 * digit w y a + digit w z d

theorem lower_budget_check :
    ∀ (w y z : F) (t a d : Bool),
      probe .l100 t (two_key w y z a d) + probe .l100 t (two_key w y z (!a) d) +
      probe .l100 t (two_key w y z a (!d)) + probe .l100 t (two_key w y z (!a) (!d)) ≤
      150000000000 := by decide +kernel

theorem lower_budget_read (w y z : F) (t a d : Bool) :
    tableSource .l100 ⟨0,0,t,two_key w y z a d⟩ +
    tableSource .l100 ⟨0,0,t,two_key w y z (!a) d⟩ +
    tableSource .l100 ⟨0,0,t,two_key w y z a (!d)⟩ +
    tableSource .l100 ⟨0,0,t,two_key w y z (!a) (!d)⟩ ≤ 3 := by
  rw [table_C_probe,table_C_probe,table_C_probe,table_C_probe,←add_div,←add_div,←add_div,
    div_le_iff₀ (by norm_num)]
  rw [show (3:ℝ) * 50000000000 = 150000000000 by norm_num]
  exact_mod_cast lower_budget_check w y z t a d

theorem label_flip (a d : Bool) :
    decide ((!a) = d) = !(decide (a = d)) := by cases a <;> cases d <;> decide

variable [Fintype J]
theorem lower_budget_single {k : J} (p : D.SinglePair k) (hpc : ¬ D.pairedChild k)
    (x : Mask A) (s : J → Bool) (act : x (D.mark k) = 0)
    (own : x (D.value k p.zero) = 0) :
    orbit_sum p (fun x s => tableSource (Profile.single p).code
      ((Profile.single p).read x s)) x s ≤ 3 := by
  have vals : x (D.value p.k p.c) = x (D.value p.i p.b) := by
    apply add_left_cancel (a:=x (D.value p.i p.b))
    rw [← map_add,←p.pair,act,double_zero]
  have code : (Profile.single p).code = .l100 := by simp [Profile.code,hpc]
  have ne := D.ht_ne p.earlier
  have ni := D.ht_ne (p.earlier.trans p.below)
  have nk := D.ht_ne p.below
  simp only [orbit_sum,code,Profile.read,singlePanel,symbol,own,act,vals,flip,ne,ne.symm,
    ni,nk,↓reduceIte,label_flip]
  exact lower_budget_read _ _ _ _ _ _

theorem marked_orbit_point (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J}
    (q : D.SinglePair j) {M : J}
    (top : D.Top (D.ht M) (D.mark q.k)) (h0 : number (Z q.k).code = 0)
    (p : D.SinglePair q.i) (hp : Z q.i = .single p) (hpc : ¬D.pairedChild q.i)
    (x : Mask A) (s : J → Bool) :
    orbit_sum p (fun x s => (Profile.single q).event 55 x s *
        tableSource (Z q.i).code ((Z q.i).read x s)) x s +
      (Profile.single q).event 55 x s *
        ind (x (D.mark q.k + D.value M true) = 0 ∧ x (D.mark M) = 0) ≤
    orbit_sum p (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) x s := by
  let Y : Draw J A := fun x s => (Profile.single q).event 55 x s *
    tableSource (Z q.i).code ((Z q.i).read x s)
  let X := panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)
  have base : orbit_sum p Y x s ≤ orbit_sum p X x s := by
    have z := jc_table_baseline Z w q x
    exact add_le_add (add_le_add (add_le_add (z s) (z _) ) (z _)) (z _)
  by_cases he : ((Profile.single q).item x s).key = 55
  · by_cases high : x (D.mark q.k + D.value M true) = 0 ∧ x (D.mark M) = 0
    · have ai := jc_flip q (p.earlier.trans p.below) x s he
      have ak := jc_flip q p.below x s he
      have aik := jc_flip q (p.earlier.trans p.below) x (flip p.k s) ak
      have pay (t : J → Bool) (ht : ((Profile.single q).item x t).key = 55) : 1 ≤ X x t := by
        obtain ⟨a,_,n⟩ := symbol_five.mp ((key55_iff q x t).mp ht).2
        have full := src_upper_one reg hh Z w hw hfr q true top h0 a n high.1 high.2
        unfold X panelExcess Profile.event
        rw [ind_oneP ht,one_mul]
        exact le_min le_rfl (le_add_of_le_of_nonneg full (w.src_range _ _ _ _ _).1)
      have xb : 4 ≤ orbit_sum p X x s := by
        have h := add_le_add (add_le_add (add_le_add (pay s he) (pay _ ai)) (pay _ ak)) (pay _ aik)
        norm_num at h
        exact h
      obtain ⟨on,v,_⟩ := symbol_five.mp ((key55_iff q x s).mp he).1
      have yb : orbit_sum p Y x s ≤ 3 := by
        simp only [orbit_sum,Y,Profile.event,ind_oneP he,ind_oneP ai,ind_oneP ak,ind_oneP aik,
          one_mul]
        rw [hp]
        exact lower_budget_single p hpc x s on ((active_bit p.zero q.b on).trans v)
      refine le_trans (add_le_add yb (mul_le_one₀ (ind_le_one _) (ind_nonneg _) (ind_le_one _))) ?_
      norm_num
      exact xb
    rw [ind_zeroP high,mul_zero,add_zero]
    exact base
  have e : (Profile.single q).event 55 x s = 0 := ind_zeroP he
  rw [e,zero_mul,add_zero]
  exact base

end Reservations.Selection.System.Transfer
