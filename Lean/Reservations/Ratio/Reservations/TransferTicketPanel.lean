import Reservations.TransferTicketMass
import Reservations.TransferTicketPrice
import Reservations.TransferHalf

/-!
# Paired donors at the same unmarked top

If all lower tickets use the paired index, the interpolation floors
alone reach 3/8. Otherwise a ticket at another index gives a second
disjoint event, leaving at least 5/16 fully covered and a 2/17 floor
everywhere else. The proof applies simultaneously to both panels.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M t : J}
    {w : OwnerPlan Z} {a : Tickets D}
    (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (ha : AssignedSingletons w) (ht : TicketNeed w a)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (pe : paired q) (eq : level D q.k = level D q.i)
    (uk : unmarked D q.k)

theorem active_two {x : Mask A} {s : J → Bool} {k : ℕ} (hk : k = 55 ∨ k = 33)
    (he : ((Profile.single q).item x s).key = k) :
    x (D.mark q.k) = 0 ∧ s q.k ≠ q.c ∧ x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
  rcases hk with rfl | rfl
  · obtain ⟨h1, h2⟩ := (key55_iff q x s).mp he
    obtain ⟨a1, _, a3⟩ := symbol_five.mp h2
    obtain ⟨d1, _, d3⟩ := symbol_five.mp h1
    exact ⟨a1, a3, d1, d3⟩
  · obtain ⟨h1, h2⟩ := (key33_iff q x s).mp he
    obtain ⟨a1, _, a3⟩ := symbol_three.mp h2
    obtain ⟨d1, _, d3⟩ := symbol_three.mp h1
    exact ⟨a1, a3, d1, d3⟩

include reg hh hw ha ht hpc pe eq uk in
theorem ticket_panel (b C z : Bool) :
    3/256 ≤ D.stageMean j b C (if z then !C else false)
      (panelExcess (Profile.single q) (if z then 55 else 33) (w.src j q.k q.c) (w.src j q.i q.b)) := by
  obtain ⟨M,d,e⟩ := pe
  have em : D.mark q.k = D.mark q.i + D.value M d :=
    (cancel_right e.symm).symm.trans (add_comm _ _)
  have tie := a.pair _ _ _ _ uk eq.symm em
  have ui : unmarked D q.i := by unfold unmarked;rw [← eq];exact uk
  have hli := top_le reg hh q.i
  have low := (shared_below reg hh em eq.symm).trans (eq.trans_lt hli)
  have lt := q.earlier.trans q.below
  have hlo : D.Below (D.ht q.i) (D.mark q.k) := fun l hl =>
    (D.height_top reg (hh.nz q.k)).1 l (le_trans (show level D q.k + 1 ≤ D.ht q.i
      by rw [eq];exact hli) hl)
  let K : ℕ := if z then 55 else 33
  let P := if z then !C else false
  let E := (Profile.single q).event K
  let F₁ := panelExcess (Profile.single q) K (w.src j q.k q.c) (w.src j q.i q.b)
  have fr : D.stageMean j b C P E = 1/32 :=
    (Profile.single q).type1_freq reg hh (code_single q hpc) b C P K (by unfold K;cases z <;> decide)
  have hk : K = 55 ∨ K = 33 := by unfold K;cases z <;> decide
  change 3/256 ≤ D.stageMean j b C P F₁
  by_cases only : ∀ r ∈ a.picks q.i, r.1 = M
  · have point (x : Mask A) (s : J → Bool) : 3/8 * E x s ≤ F₁ x s := by
      by_cases he : ((Profile.single q).item x s).key = K
      · obtain ⟨ak,nk,ai,ni⟩ := active_two q hk he
        have u := ticket_price reg hh hw ht uk q.c q.below ak nk (15/32)
          (ticket_cap reg hh ha ht uk q.c) (by norm_num)
        have l := ticket_price reg hh hw ht ui q.b lt ai ni (1/4)
          (fun v => unique_ticket_cap reg hh ht ui q.b v low only) (by norm_num)
        simp only [F₁,panelExcess,E,Profile.event,ind,ite_eq_left he,mul_one,one_mul,clipSum]
        exact le_min (by norm_num) (by linarith only [u.1,l.1])
      simp [F₁,panelExcess,E,Profile.event,ind,he]
    have h := D.stage_mono j b C P point
    rw [D.stage_mul,fr] at h
    linarith only [h]
  push Not at only
  obtain ⟨⟨t,f⟩,mem,ne⟩ := only
  have ht' : D.ht t < D.ht q.i := (a.below q.i ui _ mem).trans hli
  let Y : Draw J A := hits (D:=D) M t d f
  have ry : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) :=
    ((readable_markZero (D:=D) (i:=q.i) le_rfl).comp ind).comp₂
      (hits_at low ht' d f) (· * ·)
  have cost : 5/512 ≤ D.stageMean j b C P (fun x s => E x s * Y x s) := by
    rw [stage_below reg hh q hpc hlo Y ry b C z]
    linarith only [hits_mass reg hh q (t:=t) (M:=M) ne d f]
  have point (x : Mask A) (s : J → Bool) :
      2/17 * E x s + 15/17 * (E x s * Y x s) ≤ F₁ x s := by
    by_cases he : ((Profile.single q).item x s).key = K
    · obtain ⟨ak,nk,ai,ni⟩ := active_two q hk he
      have u := ticket_price reg hh hw ht uk q.c q.below ak nk (15/32)
        (ticket_cap reg hh ha ht uk q.c) (by norm_num)
      have l := ticket_price reg hh hw ht ui q.b lt ai ni (15/32)
        (ticket_cap reg hh ha ht ui q.b) (by norm_num)
      simp only [F₁,panelExcess,E,Profile.event,ind,ite_eq_left he,mul_one,one_mul,clipSum]
      by_cases on : s M = d
      · have off : s M ≠ !d := by rw [on];cases d <;> decide
        by_cases h : x (D.mark M) = 0
        · have p : D.PositiveC x s M d := ⟨h,by rw [← e,map_add,ak,ai,zero_add],on⟩
          rw [show Y x s = 1 by simp [Y,hits,ind,on,h]]
          refine le_min (by norm_num) ?_
          rcases tie with tu|tl
          · linarith only [u.2 _ tu p,l.1]
          linarith only [l.2 _ tl p,u.1]
        rw [show Y x s = 0 by simp [Y,hits,ind,on,h]]
        exact le_min (by norm_num) (by linarith only [u.1,l.1])
      by_cases hit : D.PositiveC x s t f ∧ s M = !d
      · rw [show Y x s = 1 by simp [Y,hits,ind,hit]]
        exact le_min (by norm_num) (by linarith only [l.2 _ mem hit.1,u.1])
      rw [show Y x s = 0 by simp [Y,hits,ind,on,hit]]
      exact le_min (by norm_num) (by linarith only [u.1,l.1])
    simp [F₁,panelExcess,E,Profile.event,ind,he]
  have h := D.stage_mono j b C P point
  rw [D.stage_add,D.stage_mul,D.stage_mul,fr] at h
  linarith only [h,cost]
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.ticket_panel
