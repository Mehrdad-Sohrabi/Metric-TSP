import Reservations.TransferSeparated

/-!
# Half of each panel for paired donors with a type-zero higher mark

The partner bit is fair, independently of either conditioned event.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z} {j : J}

def oneMark (v : Fin 1 → F) (_ : Fin 0 → Bool) : ℝ := ind (v 0 = 0)

def separatedZero (q : D.SinglePair j) : Prop :=
  (level D q.i < level D q.k ∧ ¬D.Represented (D.mark q.k)) ∨
  (level D q.k < level D q.i ∧ ¬D.Represented (D.mark q.i))

theorem half_pair (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (pe : paired q) (sep : separatedZero q)
    (hα : (w.numbers j).α ≤ 192) : paidBoth w q := by
  obtain ⟨M,bM,e⟩ := pe
  intro b C
  have hβ := (w.numbers j).beta.2
  have fresh := paired_fresh hh q e b
  have inj := inj_kji q
  let FR : Draw J A := fun x _ => ind (x (D.mark M) = 0)
  have hFR : D.mean FR = 1/2 := by
    change D.mean (fun x (_ : J → Bool) => miss (D.mark M) x) = 1/2
    rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete]
    norm_num
  have FRobs : ∀ x s, FR x s = oneMark (observe ![D.mark M] x)
      (s ∘ (Fin.elim0 : Fin 0 → J)) := fun x s => rfl
  have point : ∀ (k : ℕ) (_ : k = 55 ∨ k = 33) x s, (Profile.single q).event k x s * FR x s ≤
      panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true he)
      rw [ev, one_mul, one_mul]
      by_cases hf : x (D.mark M) = 0
      · have hfr1 : FR x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true hf)
        rw [hfr1]
        have act_n : x (D.mark q.k) = 0 ∧ s q.k ≠ q.c ∧ x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
          rcases hk with rfl | rfl
          · obtain ⟨h1, h2⟩ := (key55_iff q x s).mp he
            obtain ⟨a1, _, a3⟩ := symbol_five.mp h2
            obtain ⟨d1, _, d3⟩ := symbol_five.mp h1
            exact ⟨a1, a3, d1, d3⟩
          · obtain ⟨h1, h2⟩ := (key33_iff q x s).mp he
            obtain ⟨a1, _, a3⟩ := symbol_three.mp h2
            obtain ⟨d1, _, d3⟩ := symbol_three.mp h1
            exact ⟨a1, a3, d1, d3⟩
        obtain ⟨ak,nk,ai,ni⟩ := act_n
        have mv : x (D.value M bM) = 0 := by rw [← e,map_add,ai,ak,add_zero]
        refine le_min le_rfl ?_
        rcases sep with ⟨lt,no⟩ | ⟨lt,no⟩
        · have eq : D.mark q.k = D.mark q.i + D.value M bM :=
            (cancel_right e.symm).symm.trans (add_comm _ _)
          have top : D.Top (D.ht M) (D.mark q.k) := by
            rw [strict_top reg hh eq lt]
            exact D.height_top reg (hh.nz q.k)
          exact (src_upper_one reg hh Z w hw hfr q bM top (no_code no) ak nk
            (by rw [map_add,ak,mv,add_zero]) hf).trans
            (le_add_of_nonneg_right (w.src_range j q.i q.b x s).1)
        · have eq : D.mark q.i = D.mark q.k + D.value M bM :=
            (cancel_left e.symm).symm.trans (add_comm _ _)
          have top : D.Top (D.ht M) (D.mark q.i) := by
            rw [strict_top reg hh eq lt]
            exact D.height_top reg (hh.nz q.i)
          exact (src_lower_one reg hh Z w hw hfr q bM top (no_code no) ai ni
            (by rw [map_add,ai,mv,add_zero]) hf).trans
            (le_add_of_nonneg_left (w.src_range j q.k q.c x s).1)
      · have hfr0 : FR x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false hf)
        rw [hfr0]
        exact le_min zero_le_one (add_nonneg (w.src_range j q.k q.c x s).1
          (w.src_range j q.i q.b x s).1)
    · have ev : (Profile.single q).event k x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false he)
      rw [ev, zero_mul, zero_mul]
  unfold cSide bSide
  constructor
  · refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 (Or.inl rfl)))
    have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * FR x s) =
        8 * (D.mean (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
            D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) * (1/2)) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * FR x s)) =
          (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
              D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]) *
            oneMark (observe ![D.mark M] x)
              (s ∘ (Fin.elim0 : Fin 0 → J)))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e55_jc q (Z q.i) b C x s, FRobs]]
      rw [D.mean_mul_sum reg.complete fresh inj]
      rw [show (D.mean fun x s => oneMark (observe ![D.mark M] x)
          (s ∘ (Fin.elim0 : Fin 0 → J))) = D.mean FR from rfl, hFR]
    have hjc : D.mean (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
        D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) = 1/256 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
          (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
            D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e55_jc q (Z q.i) b C x s] at freq
      linarith
    rw [hmean, hjc]
    unfold Totals.takeC
    linarith
  · refine le_trans ?_ (D.stage_mono j b C false (point 33 (Or.inr rfl)))
    have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * FR x s) =
        8 * (D.mean (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
            D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) * (1/2)) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s * FR x s)) =
          (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
              D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]) *
            oneMark (observe ![D.mark M] x)
              (s ∘ (Fin.elim0 : Fin 0 → J)))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e33_jb q (Z q.i) b C x s, FRobs]]
      rw [D.mean_mul_sum reg.complete fresh inj]
      rw [show (D.mean fun x s => oneMark (observe ![D.mark M] x)
          (s ∘ (Fin.elim0 : Fin 0 → J))) = D.mean FR from rfl, hFR]
    have hjb : D.mean (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
        D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) = 1/256 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
          (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
            D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e33_jb q (Z q.i) b C x s] at freq
      linarith
    rw [hmean, hjb]
    unfold Totals.takeB
    linarith


end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.half_pair
