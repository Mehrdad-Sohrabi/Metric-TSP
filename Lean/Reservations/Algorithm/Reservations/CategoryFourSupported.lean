import Reservations.SingletonSupport

/-!
# Category 4 under a support hypothesis

Here are the category-4 estimates without the singleton budget or
the full-payment implication at a common unmarked top. A readable
payment supported on at most four assigned singletons suffices.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- Normalize the joint C event for any payment readable up to the donor slots. -/
theorem stage_low_payment (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (D.mark q.k)) (Y : Draw J A)
    (hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s))
    (b C : Bool) :
    D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * Y x s) =
      1/8 * D.mean (fun x s => miss (D.mark q.k) x * (miss (D.mark q.i) x * Y x s)) := by
  have e3 := q.earlier
  have e4 := q.below
  have hr : D.HighRows (D.ht q.i) ![D.value q.i q.b, D.value q.k q.c, D.value j b] :=
    highRows3 (D.top q.i q.b) (D.top q.k q.c) (D.top j b) e3 e4 (D.bound j) le_rfl
  have hj : ∀ t, D.ht q.i ≤ D.ht (![q.k, j, q.i] t) := by
    intro t
    fin_cases t <;> simp <;> omega
  let H : Draw J A := fun x s =>
    donorHigh q b C true (observe ![D.value q.i q.b,D.value q.k q.c,D.value j b] x)
      (s ∘ ![q.k, j, q.i])
  have hm {W : Draw J A} (hw : D.Readable (D.ht q.i) W) :
      D.mean (fun x s => W x s * H x s) = D.mean W * D.mean H :=
    D.mean_mul_readable hw hr ![q.k,j,q.i] (inj_kji3 q) hj (donorHigh q b C true)
  let f : Draw J A := fun x _ => miss (D.mark q.k) x * miss (D.mark q.i) x
  let g : Draw J A := fun x s => miss (D.mark q.k) x * (miss (D.mark q.i) x * Y x s)
  have low (a : A) (ha : D.Below (D.ht q.i) a) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss a x) :=
    (Readable.mask ha).comp (fun y => ind (y = 0))
  have rf : D.Readable (D.ht q.i) f :=
    (low _ hlo).comp₂ (low _ (D.mark_lower q.i)) (fun a c => a*c)
  have rg : D.Readable (D.ht q.i) g := (low _ hlo).comp₂ hy (fun a c => a*c)
  have mf : D.mean f = 1/4 := by
    have ne : q.k ≠ q.i := fun e => q.earlier.ne (congrArg D.ht e.symm)
    unfold f
    rw [D.mean_ignore,D.fair_two hh reg.complete ne]
  have e : (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
      fun x s => f x s * H x s :=
    funext fun x => funext fun s => stage_donor_split hh q b C true x s
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  unfold stageMean at freq ⊢
  rw [e,hm rf,mf] at freq
  have mh : D.mean H = 1/64 := by linarith only [freq]
  have eq : (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * Y x s)) =
      fun x s => g x s * H x s := by
    funext x s
    rw [← mul_assoc,congrFun (congrFun e x) s]
    unfold f g
    ring
  rw [eq,hm rg,mh]
  change 8 * (D.mean g * (1/64)) = 1/8 * D.mean g
  ring

theorem meanBounds_unmarked_supported (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hun : UnmarkedNeed w) (hsup : SingletonSupport w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top m (D.mark q.i)) (hm : ∀ M : J, D.ht M ≠ m)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  constructor
  · have hml := D.lower_top ta (D.mark_lower q.i)
    have hz := zero_unmarked (Z := Z) ta hm
    obtain ⟨rf,me,bd⟩ := source_outside reg hh Z w hun hsup q ta hm
    let Y := D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2)
    have point : ∀ x s, (Profile.single q).event 55 x s * Y x s ≤
        panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
      intro x s
      unfold panelExcess clipSum
      by_cases he : ((Profile.single q).item x s).key = 55
      · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event,ind,he]
        rw [ev,one_mul,one_mul]
        obtain ⟨h1,_⟩ := (key55_iff q x s).mp he
        obtain ⟨act,hv,hn⟩ := symbol_five.mp h1
        have cap : Y x s ≤ 1 := by
          have bc := bd x s
          change miss (D.mark q.i) x * Y x s ≤ 1 at bc
          rwa [show miss (D.mark q.i) x = 1 by simp [miss,ind,act],one_mul] at bc
        have hfee : Y x s ≤ w.src j q.i q.b x s :=
          src_ge_fee_zero reg hh Z w hw q.b true (q.earlier.trans q.below) hz act (by simp [hv]) hn
        exact le_min cap (hfee.trans (le_add_of_nonneg_left (w.src_range j q.k q.c x s).1))
      · simp [Profile.event,ind,he]
    refine le_trans ?_ (D.stage_mono j b C (!C) point)
    rw [stage_low_payment reg hh q hpc (below_of_top_lt tm hml) Y (rf.mono hml) b C]
    unfold Totals.takeC
    linarith only [hα,me]
  · apply meanB_of_beta_zero (w.numbers j) hβ j b C
    intro x s
    apply mul_nonneg (ind_nonneg _)
    exact le_min zero_le_one
      (add_nonneg (w.src_range j q.k q.c x s).1 (w.src_range j q.i q.b x s).1)

theorem meanBounds_category_four_supported (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w) (hsup : SingletonSupport w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m T : ℕ} (tm : D.Top m (D.mark q.k)) (ta : D.Top T (D.mark q.i))
    (hml : m < D.ht q.i) (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0)
    (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases same : m = T
  · subst T
    by_cases hM : ∃ M : J, D.ht M = m
    · obtain ⟨M,rfl⟩ := hM
      exact meanBounds_common_marked reg hh Z w hw hfr q hpc tm ta hα hβ b C
    · push Not at hM
      exact meanBounds_unmarked_supported reg hh Z w hw hun hsup q hpc tm ta hM hα hβ b C
  · exact meanBounds_unequal_tops reg hh Z w hw hfr hun q hpc tm ta same hml hα
      (by linarith) b C

end Reservations.Selection.System
