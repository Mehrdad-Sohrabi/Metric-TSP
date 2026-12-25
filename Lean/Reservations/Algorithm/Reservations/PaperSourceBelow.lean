import Reservations.PaperSourceSigns
import Reservations.PaperSourceMass

/-!
# The enhanced lower-slot source estimate

For an unrepresented upper donor with a later mark top, apply the
unrestricted lower-panel law. A lower single of type 1 uses an extra
payment, either from the upper full regime or from the minimum reserve
left by the assigned singletons. The two cases give 9/32 on J_C.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem unmarked_minimum (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ha : AssignedSingletons w)
    {j k : J} (b : Bool) (hk : D.ht k < D.ht j)
    {m : ℕ} (top : D.Top m (D.mark k)) (hu : ∀ M : J, D.ht M ≠ m)
    {x : Mask A} {s : J → Bool} (he : D.symbol x s k b = 5) :
    1/17 ≤ w.src j k b x s := by
  have budget := assigned_small reg hh Z w ha top hu b
  obtain ⟨a,c,n⟩ := symbol_five.mp he
  have h0 := zero_unmarked (Z := Z) top hu
  have fe := src_ge_fee_zero reg hh Z w hw b true hk h0 a (by simp [c]) n
  unfold extendFee at fe
  rw [stage_one reg hh (Z k) b true] at fe
  dsimp only at fe
  have hμ : (1:ℝ)/17 ≤ (1/2 - D.stageMean k b true false (w.zeroNeed k)) /
      (1 - D.stageMean k b true false (w.zeroNeed k)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hr := w.zeroRange k x s
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hr.2)]) fe

theorem jc_unmarked_point (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ha : AssignedSingletons w)
    {j : J} (q : D.SinglePair j) {m : ℕ}
    (top : D.Top m (D.mark q.k)) (hu : ∀ M : J, D.ht M ≠ m)
    (x : Mask A) (s : J → Bool) :
    16 * ((Profile.single q).event 55 x s *
      tableSource (Z q.i).code ((Z q.i).read x s)) + (Profile.single q).event 55 x s ≤
      17 * panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  by_cases he : ((Profile.single q).item x s).key = 55
  · have hi := unmarked_minimum reg hh Z w hw ha q.c q.below top hu ((key55_iff q x s).mp he).2
    have lo := event_lower_table Z w q x s he
    have hr := tableSource_range (Z q.i).code ((Z q.i).read x s)
    unfold panelExcess clipSum Profile.event
    rw [ind_oneP he,one_mul,one_mul]
    rcases min_choice (1:ℝ) (w.src j q.k q.c x s + w.src j q.i q.b x s) with eq | eq
    · rw [eq]; linarith only [hr.2]
    rw [eq]
    linarith only [lo,hi,hr.1]
  simp [panelExcess,Profile.event,ind,he]

theorem jc_bonus_lower (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    {j : J} (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (low : D.ht q.i < m)
    (hu : ¬ D.Represented (D.mark q.k))
    (p : D.SinglePair q.i) (hp : Z q.i = .single p)
    (hα : (w.numbers j).α ≤ 80) (b C : Bool) :
    (w.numbers j).takeC ≤ D.stageMean j b C (!C)
      (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have G : FreeRead (Z q.i) := hp ▸ freeSingle hh p
  have hcode : number (Z q.i).code ≠ 0 := by rw [hp]; exact code_single_ne p
  unfold Totals.takeC
  by_cases pc : D.pairedChild q.i
  · have hg := meanC_free_all reg hh Z w q hpc G hcode top low
      (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) b C
    have hl : lowC (Z q.i).code = 3/8 := by rw [hp,lowC,code_single_paired p pc];norm_num
    rw [hl] at hg
    linarith only [hg,hα]
  have base := meanC_free_table reg hh Z q hpc G hcode top low b C
  have hl : lowC (Z q.i).code = 1/4 := by rw [hp,lowC,code_single p pc];norm_num
  rw [hl] at base
  by_cases mark : ∃ M : J, D.ht M = m
  · obtain ⟨M,rfl⟩ := mark
    have h0 : number (Z q.k).code = 0 := by
      cases Z q.k with
      | empty _ => rfl
      | single r => exact (hu ⟨r.k,r.i,r.c,r.b,r.earlier,r.pair.trans (add_comm _ _)⟩).elim
      | double r => exact (hu ⟨r.i,r.k,r.d,r.b,r.lt,r.left⟩).elim
    have lt := (D.lower_top top (D.mark_lower q.k)).trans q.below
    have huc : D.Below (D.ht j) (D.mark q.k + D.value M true) :=
      D.below_add (below_of_top_lt top lt) (below_of_top_lt (D.top M true) lt)
    have hvc : D.Below (D.ht j) (D.mark M) := fun n hn => D.mark_lower M n (lt.le.trans hn)
    have mass := stage_jc_pair reg hh q hpc huc hvc b C
    have hb := D.stage_mono j b C (!C) (marked_orbit_point reg hh Z w hw hfr q top h0 p hp pc)
    rw [D.stage_add,orbit_stage p (q.earlier.trans q.below),
      orbit_stage p (q.earlier.trans q.below)] at hb
    linarith only [base,mass,hb,hα]
  push Not at mark
  have hb := D.stage_mono j b C (!C) (jc_unmarked_point reg hh Z w hw ha q top mark)
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  rw [D.stage_add,D.stage_mul,D.stage_mul] at hb
  linarith only [base,freq,hb,hα]

theorem meanBounds_below_unrep (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    {j : J} (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (low : D.ht q.i < m)
    (hu : ¬D.Represented (D.mark q.k))
    (hα : (w.numbers j).α ≤ 80) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  cases hp : Z q.i with
  | empty no =>
    have h0 : number (Z q.i).code = 0 := by rw [hp]; rfl
    exact means_zero_lower reg hh Z w hw q hpc h0 top low (by linarith) (by linarith) b C
  | single p =>
    have G : FreeRead (Z q.i) := hp ▸ freeSingle hh p
    have hcode : number (Z q.i).code ≠ 0 := by rw [hp]; exact code_single_ne p
    exact ⟨jc_bonus_lower reg hh Z w hw hfr ha q hpc top low hu p hp hα b C,
      meanB_free_all' reg hh Z w q hpc G hcode top low hβ b C⟩
  | double P =>
    have G : FreeRead (Z q.i) := hp ▸ freeDouble hh P
    have h300 : 300 ≤ number (Z q.i).code := by rw [hp]; exact code_double P
    have hcode : number (Z q.i).code ≠ 0 := by omega
    exact ⟨meanC_free_double_all reg hh Z w q hpc P hp top low (by linarith) b C,
      meanB_free_all' reg hh Z w q hpc G hcode top low hβ b C⟩
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.meanBounds_same_slot
#print axioms Reservations.Selection.System.Transfer.meanBounds_below_unrep
