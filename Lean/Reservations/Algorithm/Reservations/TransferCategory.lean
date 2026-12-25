import Reservations.TransferTops
import Reservations.AssignedSingletons
import Reservations.MeanMid

/-!
# Source estimates for the manuscript's detached transfer plan

The proofs below specialize the panel calculations to the new plan.
In particular there is no assumption about the previous selection rule.
The original module at the start of each section identifies the panel
calculation being specialized.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
variable {Z : D.Family}

/-! ## FilteredDonorTables -/

theorem meanBounds_low_quarter (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) (hlo : D.Below (D.ht q.i + 1) (D.mark q.k))
    (hQ : LowQuarter q (Z q.i))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  constructor
  · have bound := low_quarter_stage reg hh q hpc (Z q.i) hlo hQ b C
    refine le_trans (le_trans ?_ bound) (D.stage_mono j b C (!C) ?_)
    · unfold Totals.takeC
      linarith
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 55
    · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event,ind,he]
      rw [ev,one_mul,one_mul]
      obtain ⟨h1,_⟩ := (key55_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_five.mp h1
      have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
        apply (readable_read (Z q.i)).2
        intro k hk
        have hkj : k ≠ j := fun e => by rw [e] at hk; omega
        simp [flip,hkj]
      have hn' : flip j s q.i ≠ q.b := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table_all Z w hji act hn blind
        (fun h => w.floor_nonneg q.i q.b x s h)
        (fun h => w.floor_nonneg q.i q.b x (flip j s) h)
      have r0 := (w.src_range j q.k q.c x s).1
      have r1 := (w.src_range j q.i q.b x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 55 x s = 0 := by simp [Profile.event,ind,he]
      rw [ev,zero_mul,zero_mul]
  · apply meanB_of_beta_zero (w.numbers j) hβ j b C
    intro x s
    apply mul_nonneg (ind_nonneg _)
    exact le_min zero_le_one
      (add_nonneg (w.src_range j q.k q.c x s).1 (w.src_range j q.i q.b x s).1)

theorem meanBounds_single_safe (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.SinglePair q.i}
    (hZ : Z q.i = .single P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (safe : ∀ u : Fin 4 → F, combination (D.pairRows P.i P.k P.b P.c) u = D.mark q.k →
      D.pairedChild q.i ∨ normalS u ≠ 7)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hout : ∀ u : Fin 4 → F,
      combination (D.pairRows P.i P.k P.b P.c) u ≠ D.mark q.k
  · exact meanBounds_mid_span reg hh Z w q hpc hZ top hml hout
      (by linarith) (by linarith) b C
  · push Not at hout
    obtain ⟨u,hu⟩ := hout
    refine meanBounds_low_quarter reg hh Z w q hpc
      (below_of_top_lt top (by omega)) ?_ hα hβ b C
    rw [hZ]
    exact lowQuarter_single_span reg hh q P hu (safe u hu)


/-! ## CategoryFour -/

theorem meanBounds_double_all (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.Doubled q.i}
    (hZ : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hout : ∀ u : Option (Fin 4) → F,
      combination (D.singleRows P.i P.k P.l P.d P.b P.c) u ≠ D.mark q.k
  · exact meanBounds_mid_span_double reg hh Z w q hpc hZ top hml hout
      (by linarith) (by linarith) b C
  · push Not at hout
    obtain ⟨u,hu⟩ := hout
    refine meanBounds_low_quarter reg hh Z w q hpc
      (below_of_top_lt top (by omega)) ?_ hα hβ b C
    rw [hZ]
    exact lowQuarter_double_span reg hh q P hu

theorem meanBounds_upper_outside (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {W : D.SinglePair q.k}
    {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hZ : Z q.k = .single W) (hwl : D.ht W.k < D.ht q.i)
    (hspan : ∀ u : Fin 4 → F, combination (D.pairRows W.i W.k W.b W.c) u ≠ D.mark q.i)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e1 : D.ht W.i < D.ht W.k := W.earlier
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have ne : W.i ≠ W.k := fun e => by rw [e] at e1; exact lt_irrefl _ e1
  have hnz : number (Z q.k).code ≠ 0 := by rw [hZ]; exact code_single_ne W
  let G := freeSingleAt hh hZ
  have inj : Function.Injective (Sum.elim G.coins ![q.i, j]) := by
    intro a c hac
    rcases a with a | a <;> rcases c with c | c
    · exact congrArg Sum.inl (G.coin_inj hac)
    · change ![q.k, W.i, W.k] a = ![q.i, j] c at hac
      have eq := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at eq <;> omega
    · change ![q.i, j] a = ![q.k, W.i, W.k] c at hac
      have eq := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at eq <;> omega
    · have eq := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at eq ⊢ <;> omega
  have fr : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]) :=
    fresh_upper_not_span q (D.pair_fresh hh ne W.b W.c)
      (D.pair_lower W.b W.c (by omega) hwl) (D.top q.k W.zero) ta
      (D.lower_top ta (D.mark_lower q.i)) hspan b
  have hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s :=
    fun x s _ _ h33 => w.floor_nonneg q.k q.c x s h33
  have hC := meanC_upper_free reg hh Z w q hpc G hnz b C inj fr hfl
  have hB := meanB_upper_free reg hh Z w q hpc G hnz b C inj fr hfl
  have hL : (1:ℝ)/4 ≤ lowC (Z q.k).code := by
    unfold lowC
    split_ifs <;> norm_num
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith

theorem meanBounds_common_marked (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {M : J} (tm : D.Top (D.ht M) (D.mark q.k))
    (ta : D.Top (D.ht M) (D.mark q.i))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hml := D.lower_top ta (D.mark_lower q.i)
  cases hZ : Z q.i with
  | empty _ =>
    have hz : number (Z q.i).code = 0 := by rw [hZ]; rfl
    exact meanBounds_marked_zero reg hh Z w hw hfr q hpc tm hml (Or.inr ⟨ta,hz⟩)
      hα (by linarith) b C
  | double P => exact meanBounds_double_all reg hh Z w q hpc hZ tm hml hα hβ b C
  | single P =>
    by_cases hs : ∀ u : Fin 4 → F, combination (D.pairRows P.i P.k P.b P.c) u = D.mark q.k →
        D.pairedChild q.i ∨ normalS u ≠ 7
    · exact meanBounds_single_safe reg hh Z w q hpc hZ tm hml hs hα hβ b C
    push Not at hs
    obtain ⟨u,hu,_,hu7⟩ := hs
    have htop := D.unique_top (D.repr_top P.c P.b P.earlier (P.pair.trans (add_comm _ _))) ta
    have ht : D.Top (D.ht P.k) (D.mark q.k) := by rw [htop]; exact tm
    have hf := normal7_form P ht hu hu7
    cases hW : Z q.k with
    | empty _ =>
      have hz : number (Z q.k).code = 0 := by rw [hW]; rfl
      exact meanBounds_marked_zero reg hh Z w hw hfr q hpc tm hml (Or.inl ⟨tm,hz⟩)
        hα (by linarith) b C
    | double W => exact (normal7_no_double hh P ht hf W).elim
    | single W =>
      have e := D.unique_top (D.repr_top W.c W.b W.earlier (W.pair.trans (add_comm _ _))) tm
      exact meanBounds_upper_outside reg hh Z w q hpc ta hW (by omega)
        (normal7_outside hh P ht hf W) hα (by linarith) b C

theorem meanBounds_category_four (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w) (hbu : SingletonBudget w)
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
      exact meanBounds_common_unmarked reg hh Z w hw hbu q hpc tm ta hM hα hβ b C
  · exact meanBounds_unequal_tops reg hh Z w hw hfr hun q hpc tm ta same hml hα
      (by linarith) b C


/-! ## SingletonSupport -/

def SingletonSupport {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    ∃ S : Finset (J × Bool), S.card ≤ 4 ∧ (∀ r ∈ S, D.ht r.1 < D.ht k) ∧
      ∀ x s, x (D.mark k) = 0 → 0 < w.zeroNeed k x s → ∃ r ∈ S, D.PositiveC x s r.1 r.2

theorem source_outside (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hun : UnmarkedNeed w) (hsup : SingletonSupport w)
    {j : J} (q : D.SinglePair j) {m : ℕ} (ta : D.Top m (D.mark q.i))
    (hm : ∀ M : J, D.ht M ≠ m) :
    let F₀ : Draw J A := fun x s => miss (D.mark q.i) x *
      D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s
    D.Readable (m+1) F₀ ∧ 1/16 ≤ D.mean (fun x s => miss (D.mark q.k) x * F₀ x s) ∧
      (∀ x s, F₀ x s ≤ 1) := by
  let F₀ : Draw J A := fun x s => miss (D.mark q.i) x *
    D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s
  have h0 := zero_unmarked (Z := Z) ta hm
  obtain ⟨S,hs,hlt,hit⟩ := hsup _ m h0 ta hm
  have ne : q.k ≠ q.i := fun e => q.earlier.ne (congrArg D.ht e.symm)
  obtain ⟨rf,fee,one,cap⟩ := lower_fee_facts reg hh Z w hun q ta hm h0 true
  have ma : D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) = 1/2 := by
    change D.mean (fun x (_ : J → Bool) => miss (D.mark q.i) x) = 1/2
    rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete]
    norm_num
  rw [ma] at one
  have me : D.mean F₀ = 1/4 := by
    let H : Draw J A := fun x s => lowerHigh q true (observe ![D.value q.i q.b] x) (s ∘ ![q.i])
    have hH : D.mean H = 1/4 := by unfold H; linarith only [one]
    change 8 * D.mean F₀ * D.mean H = 1/2 at fee
    rw [hH] at fee
    linarith only [fee]
  have bd (x : Mask A) (s : J → Bool) : F₀ x s ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (cap x s) (miss_bounds _ _).1).trans (by
      rw [mul_one]; exact (miss_bounds _ _).2)
  refine ⟨rf, ?_, bd⟩
  let G : Draw J A := fun x s =>
    miss (D.mark q.i) x - miss (D.mark q.k) x * miss (D.mark q.i) x +
      ∑ r ∈ S, D.outsideCharge q.i q.k r x s
  have cost : D.mean G ≤ 3/8 := outside_mass reg hh ne S hs hlt
  have point (x : Mask A) (s : J → Bool) :
      F₀ x s ≤ miss (D.mark q.k) x * F₀ x s + (1/2) * G x s := by
    by_cases hk : x (D.mark q.k) = 0
    · by_cases hi : x (D.mark q.i) = 0 <;> simp [G,outsideCharge,miss,ind,hk,hi]
    by_cases hi : x (D.mark q.i) = 0
    · have eg : G x s = 1 + ∑ r ∈ S, D.singleCharge r.1 r.2 x s := by
        simp [G,outsideCharge,miss,ind,hi,hk]
      have mg : miss (D.mark q.k) x = 0 := by simp [miss,ind,hk]
      rw [eg,mg]
      have nn : ∀ r ∈ S, 0 ≤ D.singleCharge r.1 r.2 x s :=
        fun r _ => (D.single_range r.1 r.2 x s).1
      by_cases hp : 0 < w.zeroNeed q.i x s
      · obtain ⟨r,hr,h₁,h₂,h₃⟩ := hit x s hi hp
        have hitr : D.singleCharge r.1 r.2 x s = 1 := by
          simp [singleCharge,miss,ind,h₁,h₂,h₃]
        have low := single_le_sum nn hr
        linarith only [low,hitr,bd x s]
      · have zero : w.zeroNeed q.i x s = 0 :=
          le_antisymm (le_of_not_gt hp) (w.zeroRange q.i x s).1
        have μ := D.stageMean_nonneg q.i q.b true false (fun x s => (w.zeroRange q.i x s).1)
        obtain ⟨no,hp'⟩ := code_zero_empty h0
        have mb := w.zeroBudget q.i no hp' q.b true
        have lim : (1/2 - D.stageMean q.i q.b true false (w.zeroNeed q.i)) /
            (1 - D.stageMean q.i q.b true false (w.zeroNeed q.i)) ≤ 1/2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have mf : F₀ x s ≤ 1/2 := by
          unfold F₀ extendFee
          rw [stage_one reg hh (Z q.i) q.b true]
          simpa [miss,ind,hi,zero] using lim
        linarith only [mf,sum_nonneg nn]
    · simp [G,F₀,outsideCharge,miss,ind,hi,hk]
  have bound := D.mean_mono point
  rw [D.mean_add,D.mean_mul] at bound
  change 1/16 ≤ D.mean (fun x s => miss (D.mark q.k) x * F₀ x s)
  linarith only [bound,me,cost]


/-! ## CategoryFourSupported -/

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


/-! ## AssignedSingletons -/

def AssignedSingletons {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    ∃ S : Finset (J × Bool), S.card ≤ 4 ∧ (∀ r ∈ S, D.ht r.1 < m) ∧
      ∃ f : F → (S → Prop) → ℝ, f 0 (fun _ => False) = 0 ∧
        ∀ x s, w.zeroNeed k x s =
          f (x (D.mark k)) (fun r => D.PositiveC x s r.val.1 r.val.2)

theorem AssignedSingletons.support {Z : D.Family} {w : OwnerPlan Z}
    (h : AssignedSingletons w) : SingletonSupport w := by
  intro k m h0 ta hm
  obtain ⟨S,hs,hlt,f,fn,fe⟩ := h k m h0 ta hm
  refine ⟨S,hs,fun r hr => (hlt r hr).trans (D.lower_top ta (D.mark_lower k)),?_⟩
  intro x s act pos
  by_contra no
  have eq : (fun r : S => D.PositiveC x s r.val.1 r.val.2) = fun _ => False := by
    funext r
    apply propext
    exact iff_false_intro (fun ht => no ⟨r.val,r.property,ht⟩)
  rw [fe,act,eq,fn] at pos
  exact lt_irrefl _ pos

theorem AssignedSingletons.readable {Z : D.Family} {w : OwnerPlan Z}
    (h : AssignedSingletons w) : UnmarkedNeed w := by
  intro k m h0 ta hm
  obtain ⟨S,_,hlt,f,_,fe⟩ := h k m h0 ta hm
  have ht : D.Readable (m+1) (fun x s (r : S) => D.PositiveC x s r.val.1 r.val.2) :=
    Readable.pi fun r => readable_positive (Nat.lt_succ_of_lt (hlt r.val r.property)) r.val.2
  exact Readable.of_eq ((Readable.mask ta.1).comp₂ ht f) fe

theorem assigned_of_union {Z : D.Family} {w : OwnerPlan Z}
    (h : ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
      ∃ S : Finset (J × Bool), S.card ≤ 4 ∧ (∀ r ∈ S, D.ht r.1 < m) ∧
        ∀ x s, w.zeroNeed k x s = ind (∃ r ∈ S, D.PositiveC x s r.1 r.2)) :
    AssignedSingletons w := by
  intro k m h0 ta hm
  obtain ⟨S,hs,hlt,fe⟩ := h k m h0 ta hm
  refine ⟨S,hs,hlt,fun _ hits => ind (∃ r, hits r),by simp [ind],?_⟩
  intro x s
  rw [fe]
  apply ind_iff
  constructor
  · rintro ⟨r,hr,hp⟩
    exact ⟨⟨r,hr⟩,hp⟩
  · rintro ⟨⟨r,hr⟩,hp⟩
    exact ⟨r,hr,hp⟩

theorem meanBounds_category_four_assigned (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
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
  exact meanBounds_category_four_supported reg hh Z w hw hfr ha.readable ha.support
    q hpc tm ta hml hα hβ b C

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.meanBounds_category_four_assigned
